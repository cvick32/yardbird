use std::{
    cell::{OnceCell, RefCell},
    collections::{BTreeMap, HashMap},
    time::Duration,
};

use cvc5::{Kind, Solver, Sort, Term, TermManager};
use smt2parser::concrete::{
    AttributeValue, Command, Constant, Identifier, QualIdentifier, Sort as SmtSort, Symbol,
    Term as SmtTerm,
};
use smt2parser::visitors::Index;

use crate::{
    solver::{SolverCheckResult, YardbirdSolver},
    utils::{SolverStatistics, StatisticsValue},
    SolverBackend,
};

type ObservedApplications = HashMap<QualIdentifier, HashMap<Vec<Term>, Term>>;

struct CapturedValue {
    native: Term,
    text: String,
}

pub struct Cvc5SolverBackend {
    tm: RefCell<TermManager>,
    solver: Solver,
    sorts: HashMap<String, Sort>,
    terms: HashMap<String, Term>,
    tracked_labels: Vec<(String, Term)>,
    model_value_cache: HashMap<SmtTerm, CapturedValue>,
    // Only materialized if a trace needs to evaluate a new term.
    observed_applications: OnceCell<ObservedApplications>,
    trace_rewriter: OnceCell<RefCell<Solver>>,
    unsat_core_cache: Vec<String>,
    solver_statistics: SolverStatistics,
    last_result: Option<SolverCheckResult>,
    reason_unknown: Option<String>,
    model_captured: bool,
    arrays_exp: bool,
}

impl Cvc5SolverBackend {
    pub(crate) fn new(logic: &str, arrays_exp: bool) -> anyhow::Result<Self> {
        let tm = TermManager::new();
        let mut solver = Solver::new(&tm);
        solver.set_option("produce-models", "true")?;
        solver.set_option("produce-unsat-cores", "true")?;
        solver.set_option("produce-unsat-assumptions", "true")?;
        solver.set_option("incremental", "true")?;
        solver.set_option("arrays-exp", if arrays_exp { "true" } else { "false" })?;
        solver.set_option("mbqi", "true")?;
        solver.set_option("e-matching", "true")?;
        solver.set_logic(logic)?;

        Ok(Self {
            tm: RefCell::new(tm),
            solver,
            sorts: HashMap::new(),
            terms: HashMap::new(),
            tracked_labels: vec![],
            model_value_cache: HashMap::new(),
            observed_applications: OnceCell::new(),
            trace_rewriter: OnceCell::new(),
            unsat_core_cache: vec![],
            solver_statistics: SolverStatistics::new(),
            last_result: None,
            reason_unknown: None,
            model_captured: false,
            arrays_exp,
        })
    }

    fn convert_sort(&mut self, sort: &SmtSort) -> anyhow::Result<Sort> {
        match sort {
            SmtSort::Simple { identifier } => self.convert_simple_sort(identifier),
            SmtSort::Parameterized {
                identifier,
                parameters,
            } if identifier_name(identifier) == "Array" && parameters.len() == 2 => {
                let index_sort = self.convert_sort(&parameters[0])?;
                let element_sort = self.convert_sort(&parameters[1])?;
                Ok(self
                    .tm
                    .borrow_mut()
                    .mk_array_sort(index_sort, element_sort)?)
            }
            SmtSort::Parameterized {
                identifier,
                parameters,
            } => {
                anyhow::bail!(
                    "unsupported CVC5 parameterized sort: {} with {} parameter(s)",
                    identifier_name(identifier),
                    parameters.len()
                )
            }
        }
    }

    fn convert_sort_ref(&self, sort: &SmtSort) -> anyhow::Result<Sort> {
        match sort {
            SmtSort::Simple { identifier } => self.convert_simple_sort_ref(identifier),
            SmtSort::Parameterized {
                identifier,
                parameters,
            } if identifier_name(identifier) == "Array" && parameters.len() == 2 => {
                let index_sort = self.convert_sort_ref(&parameters[0])?;
                let element_sort = self.convert_sort_ref(&parameters[1])?;
                Ok(self
                    .tm
                    .borrow_mut()
                    .mk_array_sort(index_sort, element_sort)?)
            }
            SmtSort::Parameterized {
                identifier,
                parameters,
            } => {
                anyhow::bail!(
                    "unsupported CVC5 parameterized sort: {} with {} parameter(s)",
                    identifier_name(identifier),
                    parameters.len()
                )
            }
        }
    }

    fn convert_simple_sort(&mut self, identifier: &Identifier) -> anyhow::Result<Sort> {
        match identifier {
            Identifier::Simple { symbol } => match symbol.0.as_str() {
                "Bool" => Ok(self.tm.borrow_mut().boolean_sort()),
                "Int" => Ok(self.tm.borrow_mut().integer_sort()),
                name => {
                    if let Some(sort) = self.sorts.get(name) {
                        Ok(sort.clone())
                    } else {
                        let sort = self.solver.declare_sort(name, 0);
                        self.sorts.insert(name.to_string(), sort.clone());
                        Ok(sort)
                    }
                }
            },
            Identifier::Indexed { symbol, indices } if symbol.0 == "BitVec" => {
                let width = single_numeral_index("BitVec sort", indices)?;
                Ok(self.tm.borrow_mut().mk_bv_sort(width)?)
            }
            Identifier::Indexed { symbol, .. } => {
                anyhow::bail!("unsupported CVC5 indexed sort: {}", symbol.0)
            }
        }
    }

    fn convert_simple_sort_ref(&self, identifier: &Identifier) -> anyhow::Result<Sort> {
        match identifier {
            Identifier::Simple { symbol } => match symbol.0.as_str() {
                "Bool" => Ok(self.tm.borrow_mut().boolean_sort()),
                "Int" => Ok(self.tm.borrow_mut().integer_sort()),
                name => Ok(self
                    .sorts
                    .get(name)
                    .cloned()
                    .unwrap_or_else(|| self.tm.borrow_mut().mk_uninterpreted_sort(name))),
            },
            Identifier::Indexed { symbol, indices } if symbol.0 == "BitVec" => {
                let width = single_numeral_index("BitVec sort", indices)?;
                Ok(self.tm.borrow_mut().mk_bv_sort(width)?)
            }
            Identifier::Indexed { symbol, .. } => {
                anyhow::bail!("unsupported CVC5 indexed sort: {}", symbol.0)
            }
        }
    }

    fn convert_term(&self, term: &SmtTerm) -> anyhow::Result<Term> {
        match term {
            SmtTerm::Constant(constant) => self.convert_constant(constant),
            SmtTerm::QualIdentifier(qual_identifier) => {
                self.convert_qual_identifier(qual_identifier)
            }
            SmtTerm::Application {
                qual_identifier,
                arguments,
            } => self.convert_application(qual_identifier, arguments),
            SmtTerm::Forall { .. } => {
                anyhow::bail!("CVC5 forall conversion requires assertion context")
            }
            SmtTerm::Let { .. }
            | SmtTerm::Lambda { .. }
            | SmtTerm::Exists { .. }
            | SmtTerm::Match { .. }
            | SmtTerm::Attributes { .. } => {
                anyhow::bail!("unsupported CVC5 term: {term}")
            }
        }
    }

    fn convert_assertion_term(&mut self, term: &SmtTerm) -> anyhow::Result<Term> {
        match term {
            SmtTerm::Forall { vars, term } => self.convert_quantifier(Kind::Forall, vars, term),
            SmtTerm::Exists { vars, term } => self.convert_quantifier(Kind::Exists, vars, term),
            SmtTerm::Constant(constant) => self.convert_constant(constant),
            SmtTerm::QualIdentifier(qual_identifier) => {
                self.convert_qual_identifier(qual_identifier)
            }
            SmtTerm::Application {
                qual_identifier,
                arguments,
            } => {
                let args = arguments
                    .iter()
                    .map(|term| self.convert_assertion_term(term))
                    .collect::<anyhow::Result<Vec<_>>>()?;
                self.make_application(qual_identifier, args)
            }
            SmtTerm::Let { .. }
            | SmtTerm::Lambda { .. }
            | SmtTerm::Match { .. }
            | SmtTerm::Attributes { .. } => {
                anyhow::bail!("unsupported CVC5 assertion term: {term}")
            }
        }
    }

    fn convert_quantifier(
        &mut self,
        kind: Kind,
        vars: &[(Symbol, SmtSort)],
        term: &SmtTerm,
    ) -> anyhow::Result<Term> {
        let mut bound_vars = Vec::with_capacity(vars.len());
        let mut shadowed_terms = Vec::with_capacity(vars.len());

        for (symbol, sort) in vars {
            let sort = self.convert_sort(sort)?;
            bound_vars.push(self.tm.borrow_mut().mk_var(sort, &symbol.0)?);
        }
        for ((symbol, _), var) in vars.iter().zip(&bound_vars) {
            let previous = self.terms.insert(symbol.0.clone(), var.clone());
            shadowed_terms.push((symbol.0.clone(), previous));
        }

        let body_result = self.convert_assertion_term(term);

        for (name, previous) in shadowed_terms.into_iter().rev() {
            if let Some(previous) = previous {
                self.terms.insert(name, previous);
            } else {
                self.terms.remove(&name);
            }
        }

        let body = body_result?;
        let variable_list = self
            .tm
            .borrow_mut()
            .mk_term(Kind::VariableList, &bound_vars)?;
        Ok(self.tm.borrow_mut().mk_term(kind, &[variable_list, body])?)
    }

    fn convert_constant(&self, constant: &Constant) -> anyhow::Result<Term> {
        match constant {
            Constant::Numeral(value) => Ok(self
                .tm
                .borrow_mut()
                .mk_integer_from_str(&value.to_string())?),
            Constant::Decimal(value) => {
                Ok(self.tm.borrow_mut().mk_real_from_str(&value.to_string())?)
            }
            Constant::Hexadecimal(hex_bytes) => {
                let bit_width = (hex_bytes.len() * 4) as u32;
                let hex_value = hex_bytes
                    .iter()
                    .map(|digit| format!("{digit:x}"))
                    .collect::<String>();
                Ok(self
                    .tm
                    .borrow_mut()
                    .mk_bv_from_str(bit_width, &hex_value, 16)?)
            }
            Constant::Binary(_) => {
                anyhow::bail!("CVC5 binary constants are not part of the current Z3 parity set")
            }
            Constant::String(_) => anyhow::bail!("CVC5 string constants are unsupported"),
        }
    }

    fn convert_qual_identifier(&self, qual_identifier: &QualIdentifier) -> anyhow::Result<Term> {
        match qual_identifier {
            QualIdentifier::Simple {
                identifier: Identifier::Indexed { symbol, indices },
            } if symbol.0.starts_with("bv") => self.convert_indexed_bv_literal(&symbol.0, indices),
            _ => {
                let name = qual_identifier.get_name();
                match name.as_str() {
                    "true" => Ok(self.tm.borrow_mut().mk_true()),
                    "false" => Ok(self.tm.borrow_mut().mk_false()),
                    _ => self
                        .terms
                        .get(&name)
                        .cloned()
                        .ok_or_else(|| anyhow::anyhow!("unknown CVC5 term symbol: {name}")),
                }
            }
        }
    }

    fn convert_application(
        &self,
        qual_identifier: &QualIdentifier,
        arguments: &[SmtTerm],
    ) -> anyhow::Result<Term> {
        let args = arguments
            .iter()
            .map(|term| self.convert_term(term))
            .collect::<anyhow::Result<Vec<_>>>()?;

        self.make_application(qual_identifier, args)
    }

    fn make_application(
        &self,
        qual_identifier: &QualIdentifier,
        args: Vec<Term>,
    ) -> anyhow::Result<Term> {
        if let Some((symbol, indices)) = indexed_identifier_parts(qual_identifier) {
            if symbol.starts_with("bv") {
                return self.convert_indexed_bv_literal(symbol, indices);
            }
            return self.make_indexed_application(symbol, indices, args);
        }

        let name = qual_identifier.get_name();

        if name == "const" {
            return self.make_const_array(qual_identifier, args);
        }

        let apply = |kind| Ok(self.tm.borrow_mut().mk_term(kind, &args)?);
        match name.as_str() {
            "=" if args.len() == 2 => apply(Kind::Equal),
            "and" if args.is_empty() => Ok(self.tm.borrow_mut().mk_true()),
            "and" if args.len() == 1 => Ok(args[0].clone()),
            "and" => apply(Kind::And),
            "or" if args.is_empty() => Ok(self.tm.borrow_mut().mk_false()),
            "or" if args.len() == 1 => Ok(args[0].clone()),
            "or" => apply(Kind::Or),
            "not" if args.len() == 1 => apply(Kind::Not),
            "=>" if args.len() == 2 => apply(Kind::Implies),
            "ite" if args.len() == 3 => apply(Kind::Ite),
            "+" => apply(Kind::Add),
            "-" if args.len() == 1 => apply(Kind::Neg),
            "-" => apply(Kind::Sub),
            "*" => apply(Kind::Mult),
            "/" if args.len() == 2 => apply(Kind::IntsDivision),
            "mod" if args.len() == 2 => apply(Kind::IntsModulus),
            ">" if args.len() == 2 => apply(Kind::Gt),
            ">=" if args.len() == 2 => apply(Kind::Geq),
            "<" if args.len() == 2 => apply(Kind::Lt),
            "<=" if args.len() == 2 => apply(Kind::Leq),
            "select" if args.len() == 2 => apply(Kind::Select),
            "store" if args.len() == 3 => apply(Kind::Store),
            "concat" if args.len() == 2 => apply(Kind::BitvectorConcat),
            "bvule" if args.len() == 2 => apply(Kind::BitvectorUle),
            "bvult" if args.len() == 2 => apply(Kind::BitvectorUlt),
            "bvuge" if args.len() == 2 => apply(Kind::BitvectorUge),
            "bvugt" if args.len() == 2 => apply(Kind::BitvectorUgt),
            "bvsle" if args.len() == 2 => apply(Kind::BitvectorSle),
            "bvslt" if args.len() == 2 => apply(Kind::BitvectorSlt),
            "bvsge" if args.len() == 2 => apply(Kind::BitvectorSge),
            "bvsgt" if args.len() == 2 => apply(Kind::BitvectorSgt),
            "bvadd" if args.len() >= 2 => {
                self.make_left_associative_bv_term(Kind::BitvectorAdd, args)
            }
            "bvsub" if args.len() == 2 => apply(Kind::BitvectorSub),
            "bvmul" if args.len() >= 2 => {
                self.make_left_associative_bv_term(Kind::BitvectorMult, args)
            }
            "bvand" if args.len() >= 2 => {
                self.make_left_associative_bv_term(Kind::BitvectorAnd, args)
            }
            "bvor" if args.len() >= 2 => {
                self.make_left_associative_bv_term(Kind::BitvectorOr, args)
            }
            "bvxor" if args.len() >= 2 => {
                self.make_left_associative_bv_term(Kind::BitvectorXor, args)
            }
            "bvnot" if args.len() == 1 => apply(Kind::BitvectorNot),
            "bvneg" if args.len() == 1 => apply(Kind::BitvectorNeg),
            "bvlshr" if args.len() == 2 => apply(Kind::BitvectorLshr),
            "bvashr" if args.len() == 2 => apply(Kind::BitvectorAshr),
            "bvshl" if args.len() == 2 => apply(Kind::BitvectorShl),
            "bvudiv" if args.len() == 2 => apply(Kind::BitvectorUdiv),
            "bvurem" if args.len() == 2 => apply(Kind::BitvectorUrem),
            "bvsdiv" if args.len() == 2 => apply(Kind::BitvectorSdiv),
            "bvsrem" if args.len() == 2 => apply(Kind::BitvectorSrem),
            "bvsmod" if args.len() == 2 => apply(Kind::BitvectorSmod),
            _ => {
                if let Some(function) = self.terms.get(&name) {
                    let children = std::iter::once(function.clone())
                        .chain(args)
                        .collect::<Vec<_>>();
                    Ok(self.tm.borrow_mut().mk_term(Kind::ApplyUf, &children)?)
                } else {
                    anyhow::bail!("unsupported CVC5 application: {name}")
                }
            }
        }
    }

    fn make_const_array(
        &self,
        qual_identifier: &QualIdentifier,
        args: Vec<Term>,
    ) -> anyhow::Result<Term> {
        if args.len() != 1 {
            anyhow::bail!("CVC5 const array expects one value argument");
        }

        let QualIdentifier::Sorted { sort, .. } = qual_identifier else {
            anyhow::bail!("CVC5 const array requires a sorted `(as const Sort)` identifier");
        };

        let array_sort = self.convert_sort_ref(sort)?;
        Ok(self
            .tm
            .borrow_mut()
            .mk_const_array(array_sort, args[0].clone())?)
    }

    fn make_left_associative_bv_term(&self, kind: Kind, args: Vec<Term>) -> anyhow::Result<Term> {
        let mut terms = args.into_iter();
        let Some(mut result) = terms.next() else {
            anyhow::bail!("bitvector operation requires at least one argument");
        };

        for term in terms {
            result = self.tm.borrow_mut().mk_term(kind, &[result, term])?;
        }

        Ok(result)
    }

    fn make_indexed_application(
        &self,
        function_name: &str,
        indices: &[Index],
        args: Vec<Term>,
    ) -> anyhow::Result<Term> {
        match function_name {
            "extract" if args.len() == 1 && indices.len() == 2 => {
                let high = numeral_index("extract high", &indices[0])?;
                let low = numeral_index("extract low", &indices[1])?;
                let op = self
                    .tm
                    .borrow_mut()
                    .mk_op(Kind::BitvectorExtract, &[high, low])?;
                Ok(self.tm.borrow_mut().mk_term_from_op(op, &args)?)
            }
            "zero_extend" if args.len() == 1 && indices.len() == 1 => {
                let extension = numeral_index("zero_extend", &indices[0])?;
                let op = self
                    .tm
                    .borrow_mut()
                    .mk_op(Kind::BitvectorZeroExtend, &[extension])?;
                Ok(self.tm.borrow_mut().mk_term_from_op(op, &args)?)
            }
            "sign_extend" if args.len() == 1 && indices.len() == 1 => {
                let extension = numeral_index("sign_extend", &indices[0])?;
                let op = self
                    .tm
                    .borrow_mut()
                    .mk_op(Kind::BitvectorSignExtend, &[extension])?;
                Ok(self.tm.borrow_mut().mk_term_from_op(op, &args)?)
            }
            _ => anyhow::bail!(
                "unsupported CVC5 indexed application: (_ {function_name} {}) with {} argument(s)",
                indices
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(" "),
                args.len()
            ),
        }
    }

    fn convert_indexed_bv_literal(&self, symbol: &str, indices: &[Index]) -> anyhow::Result<Term> {
        let value = symbol
            .strip_prefix("bv")
            .ok_or_else(|| anyhow::anyhow!("bitvector literal must start with bv: {symbol}"))?;
        let width = single_numeral_index("bitvector literal", indices)?;
        Ok(self.tm.borrow_mut().mk_bv_from_str(width, value, 10)?)
    }

    fn record_check_result(
        &mut self,
        result: Result<cvc5::SmtResult, cvc5::Error>,
    ) -> SolverCheckResult {
        self.reason_unknown = match &result {
            Ok(r) if r.is_unknown() => Some(format!("{:?}", r.unknown_explanation())),
            Err(error) => Some(error.to_string()),
            _ => None,
        };
        let check_result = result
            .as_ref()
            .map(SolverCheckResult::from_cvc5)
            .unwrap_or(SolverCheckResult::Unknown);
        self.unsat_core_cache.clear();
        self.observed_applications.take();
        self.last_result = Some(check_result);
        self.model_captured = false;
        if check_result != SolverCheckResult::Sat {
            self.model_value_cache.clear();
        }
        check_result
    }

    /// Index observed UF results by their model arguments. This lets a trace
    /// reuse f(x) at f(y) when the captured model gives x and y the same value.
    fn observed_applications(&self) -> &ObservedApplications {
        self.observed_applications.get_or_init(|| {
            let mut applications = ObservedApplications::new();
            for (term, value) in &self.model_value_cache {
                let SmtTerm::Application {
                    qual_identifier,
                    arguments,
                } = term
                else {
                    continue;
                };
                if !self.terms.contains_key(&qual_identifier.get_name()) {
                    continue;
                }
                let values: Option<Vec<_>> = arguments
                    .iter()
                    .map(|arg| self.model_value_cache.get(arg).map(|v| v.native.clone()))
                    .collect();
                if let Some(values) = values {
                    applications
                        .entry(qual_identifier.clone())
                        .or_default()
                        .insert(values, value.native.clone());
                }
            }
            applications
        })
    }

    /// Rebuild a ground trace term from observations of the latest SAT check.
    /// Unobserved symbols stay symbolic. The separate rewriter has no assertions
    /// or model, so simplification cannot consult a later incremental solver state.
    fn rewrite_observed(&self, term: &SmtTerm) -> anyhow::Result<Option<Term>> {
        if let Some(value) = self.model_value_cache.get(term) {
            return Ok(Some(value.native.clone()));
        }
        let SmtTerm::Application {
            qual_identifier,
            arguments,
        } = term
        else {
            return Ok(self.convert_term(term).ok());
        };
        let mut args = Vec::with_capacity(arguments.len());
        for argument in arguments {
            let Some(value) = self.rewrite_observed(argument)? else {
                return Ok(None);
            };
            args.push(value);
        }
        if self.terms.contains_key(&qual_identifier.get_name()) {
            if let Some(value) = self
                .observed_applications()
                .get(qual_identifier)
                .and_then(|entries| entries.get(&args))
            {
                return Ok(Some(value.clone()));
            }
        }
        let Ok(application) = self.make_application(qual_identifier, args) else {
            return Ok(None);
        };
        let rewriter = self
            .trace_rewriter
            .get_or_init(|| RefCell::new(Solver::new(&self.tm.borrow())));
        Ok(Some(rewriter.borrow_mut().simplify(application, false)?))
    }

    fn current_unsat_core_labels(&self) -> anyhow::Result<Vec<String>> {
        Ok(self
            .solver
            .get_unsat_assumptions()?
            .iter()
            .map(|assumption| {
                self.tracked_labels
                    .iter()
                    .find(|(_, label_term)| label_term == assumption)
                    .map(|(label, _)| label.clone())
                    .unwrap_or_else(|| assumption.to_string())
            })
            .collect())
    }
}

fn join_from_cvc5_statistics(
    stats: &mut SolverStatistics,
    mut cvc5_stats: cvc5::Statistics,
) -> anyhow::Result<()> {
    cvc5_stats.iter_init(true, false);
    while cvc5_stats.iter_has_next()? {
        let (name, stat) = cvc5_stats.iter_next()?;
        if stat.is_histogram() {
            let histogram = stat.get_histogram()?;
            let total = histogram.iter().map(|(_, value)| *value).sum::<u64>();
            stats.insert(name.clone(), StatisticsValue::UInt(total));
            for (bucket, value) in histogram {
                stats.insert(format!("{name}::{bucket}"), StatisticsValue::UInt(value));
            }
        } else if stat.is_int() {
            let value = stat.get_int()?;
            if let Ok(value) = u64::try_from(value) {
                stats.insert(name, StatisticsValue::UInt(value));
            } else {
                stats.insert(name, StatisticsValue::Double(value as f64));
            }
        } else if stat.is_double() {
            stats.insert(name, StatisticsValue::Double(stat.get_double()?));
        }
    }

    alias_cvc5_statistics(stats);
    Ok(())
}

fn alias_cvc5_statistics(stats: &mut SolverStatistics) {
    copy_first_cvc5_stat(stats, "conflicts", &["sat::conflicts"]);
    copy_first_cvc5_stat(stats, "decisions", &["sat::decisions"]);
    copy_first_cvc5_stat(stats, "propagations", &["sat::propagations"]);
    copy_first_cvc5_stat(
        stats,
        "quant instantiations",
        &["Instantiate::Instantiations_Total"],
    );
    copy_first_cvc5_stat(
        stats,
        "array ax1",
        &[
            "resource::steps::inference-id::ARRAYS_READ_OVER_WRITE_1",
            "theory::arrays::inferencesFact::ARRAYS_READ_OVER_WRITE_1",
        ],
    );
    if !copy_first_cvc5_stat(
        stats,
        "array ax2",
        &["resource::steps::inference-id::ARRAYS_READ_OVER_WRITE"],
    ) && !copy_sum_cvc5_stats(
        stats,
        "array ax2",
        &[
            "theory::arrays::inferencesFact::ARRAYS_READ_OVER_WRITE",
            "theory::arrays::inferencesLemma::ARRAYS_READ_OVER_WRITE",
        ],
    ) {
        copy_first_cvc5_stat(
            stats,
            "array ax2",
            &["theory::arrays::number of Row lemmas"],
        );
    }
    copy_first_cvc5_stat(
        stats,
        "array ext ax",
        &[
            "resource::steps::inference-id::ARRAYS_EXT",
            "theory::arrays::inferencesLemma::ARRAYS_EXT",
            "theory::arrays::number of Ext lemmas",
        ],
    );

    if let Some(starts) = stats.get_f64("sat::starts") {
        stats.insert(
            "restarts".to_string(),
            StatisticsValue::Double((starts - 1.0).max(0.0)),
        );
    }
}

fn copy_first_cvc5_stat(stats: &mut SolverStatistics, alias: &str, source_keys: &[&str]) -> bool {
    if let Some(value) = source_keys.iter().find_map(|key| stats.get_f64(key)) {
        stats.insert(alias.to_string(), StatisticsValue::Double(value));
        true
    } else {
        false
    }
}

fn copy_sum_cvc5_stats(stats: &mut SolverStatistics, alias: &str, source_keys: &[&str]) -> bool {
    let mut saw_source = false;
    let value = source_keys
        .iter()
        .filter_map(|key| {
            let value = stats.get_f64(key);
            saw_source |= value.is_some();
            value
        })
        .sum::<f64>();

    if saw_source {
        stats.insert(alias.to_string(), StatisticsValue::Double(value));
    }
    saw_source
}

impl YardbirdSolver for Cvc5SolverBackend {
    fn set_timeout_millis(&mut self, timeout: u32) -> anyhow::Result<()> {
        Ok(self.solver.set_option("tlimit-per", &timeout.to_string())?)
    }

    fn backend(&self) -> SolverBackend {
        SolverBackend::Cvc5
    }

    fn solver_parameters(&self) -> BTreeMap<String, String> {
        BTreeMap::from([
            ("arrays-exp".to_string(), self.arrays_exp.to_string()),
            ("e-matching".to_string(), "true".to_string()),
            ("mbqi".to_string(), "true".to_string()),
            ("incremental".to_string(), "true".to_string()),
            ("produce-models".to_string(), "true".to_string()),
            ("produce-unsat-assumptions".to_string(), "true".to_string()),
            ("produce-unsat-cores".to_string(), "true".to_string()),
        ])
    }

    fn accept_command(&mut self, command: &Command) -> anyhow::Result<()> {
        match command {
            Command::DeclareSort { symbol, arity } => {
                if *arity != 0u32.into() {
                    anyhow::bail!("CVC5 backend only supports zero-arity declare-sort: {symbol}");
                }
                let sort = self.solver.declare_sort(&symbol.0, 0);
                self.sorts.insert(symbol.0.clone(), sort);
                Ok(())
            }
            Command::DeclareConst { symbol, sort } => {
                let cvc5_sort = self.convert_sort(sort)?;
                let term = self.solver.declare_fun(&symbol.0, &[], cvc5_sort)?;
                self.terms.insert(symbol.0.clone(), term);
                Ok(())
            }
            Command::DeclareFun {
                symbol,
                parameters,
                sort,
            } => {
                let domain = parameters
                    .iter()
                    .map(|sort| self.convert_sort(sort))
                    .collect::<anyhow::Result<Vec<_>>>()?;
                let codomain = self.convert_sort(sort)?;
                let term = self.solver.declare_fun(&symbol.0, &domain, codomain)?;
                self.terms.insert(symbol.0.clone(), term);
                Ok(())
            }
            Command::DefineFun { sig, term } if sig.parameters.is_empty() => {
                let value = self.convert_assertion_term(term)?;
                self.terms.insert(sig.name.0.clone(), value);
                Ok(())
            }
            Command::SetOption { keyword, value } => {
                if let Some(value) = attribute_value_to_option_string(value) {
                    anyhow::ensure!(
                        keyword.0 != "mbqi" || value == "true",
                        "Yardbird requires MBQI for cvc5"
                    );
                    self.solver.set_option(&keyword.0, &value)?;
                }
                Ok(())
            }
            Command::SetLogic { symbol } => {
                self.solver.set_logic(&symbol.0)?;
                Ok(())
            }
            Command::DefineFun { sig, .. } => {
                anyhow::bail!(
                    "CVC5 backend only supports zero-argument define-fun: {}",
                    sig.name.0
                )
            }
            _ => Ok(()),
        }
    }

    fn create_variable(&mut self, symbol: &Symbol, sort: &SmtSort) -> anyhow::Result<()> {
        let cvc5_sort = self.convert_sort(sort)?;
        let term = self.tm.borrow_mut().mk_var(cvc5_sort, &symbol.0)?;
        self.terms.insert(symbol.0.clone(), term);
        Ok(())
    }

    fn assert_term(&mut self, term: &SmtTerm) -> anyhow::Result<()> {
        let cvc5_term = self.convert_assertion_term(term)?;
        self.solver.assert_formula(cvc5_term)?;
        Ok(())
    }

    fn assert_not_term(&mut self, term: &SmtTerm) -> anyhow::Result<()> {
        let cvc5_term = self.convert_assertion_term(term)?;
        let not_term = self.tm.borrow_mut().mk_term(Kind::Not, &[cvc5_term])?;
        self.solver.assert_formula(not_term)?;
        Ok(())
    }

    fn assert_terms_conjunctively(&mut self, terms: &[SmtTerm]) -> anyhow::Result<()> {
        match terms {
            [] => Ok(()),
            [term] => self.assert_term(term),
            _ => {
                let children = terms
                    .iter()
                    .map(|term| self.convert_assertion_term(term))
                    .collect::<anyhow::Result<Vec<_>>>()?;
                let conjunction = self.tm.borrow_mut().mk_term(Kind::And, &children)?;
                self.solver.assert_formula(conjunction)?;
                Ok(())
            }
        }
    }

    fn assert_tracked_term(&mut self, term: &SmtTerm, label: &str) -> anyhow::Result<()> {
        let boolean_sort = self.tm.borrow_mut().boolean_sort();
        let label_term = self.tm.borrow_mut().mk_const(boolean_sort, label)?;
        let cvc5_term = self.convert_assertion_term(term)?;
        let implication = self
            .tm
            .borrow_mut()
            .mk_term(Kind::Implies, &[label_term.clone(), cvc5_term])?;
        self.solver.assert_formula(implication)?;
        self.tracked_labels.push((label.to_string(), label_term));
        Ok(())
    }

    fn push(&mut self) {
        self.solver.push(1).expect("push cvc5 scope");
    }

    fn pop(&mut self, levels: u32) {
        self.solver.pop(levels).expect("pop cvc5 scopes");
    }

    fn check_sat(&mut self) -> SolverCheckResult {
        let assumptions = self
            .tracked_labels
            .iter()
            .map(|(_, term)| term.clone())
            .collect::<Vec<_>>();
        let result = if assumptions.is_empty() {
            self.solver.check_sat()
        } else {
            self.solver.check_sat_assuming(&assumptions)
        };
        self.record_check_result(result)
    }

    fn check_sat_assuming(&mut self, assumptions: &[SmtTerm]) -> SolverCheckResult {
        let mut cvc5_assumptions = self
            .tracked_labels
            .iter()
            .map(|(_, term)| term.clone())
            .collect::<Vec<_>>();
        cvc5_assumptions.extend(assumptions.iter().map(|term| {
            self.convert_assertion_term(term)
                .expect("CVC5 check assumption must be boolean")
        }));
        let result = self.solver.check_sat_assuming(&cvc5_assumptions);
        self.record_check_result(result)
    }

    fn capture_model(&mut self, terms: &[SmtTerm]) -> anyhow::Result<()> {
        if self.last_result != Some(SolverCheckResult::Sat) {
            anyhow::bail!("a CVC5 model can only be captured after SAT");
        }

        self.model_captured = false;
        self.observed_applications.take();
        self.model_value_cache.clear();
        let values = terms
            .iter()
            .map(|term| {
                let cvc5_term = self.convert_term(term)?;
                let native = self.solver.get_value(cvc5_term)?;
                let text = normalize_model_value(native.to_string());
                Ok((term.clone(), CapturedValue { native, text }))
            })
            .collect::<anyhow::Result<HashMap<_, _>>>()?;
        self.model_value_cache = values;
        self.model_captured = true;
        Ok(())
    }

    fn capture_unsat_core(&mut self) -> anyhow::Result<()> {
        self.unsat_core_cache = if self.last_result == Some(SolverCheckResult::Unsat)
            && !self.tracked_labels.is_empty()
        {
            self.current_unsat_core_labels()?
        } else {
            vec![]
        };
        Ok(())
    }

    fn record_statistics(&mut self, solver_elapsed: Duration) {
        join_from_cvc5_statistics(&mut self.solver_statistics, self.solver.get_statistics())
            .expect("read cvc5 statistics");
        self.solver_statistics
            .add_time("solver_time", solver_elapsed.as_secs_f64());
    }

    fn has_model(&self) -> bool {
        self.model_captured
    }

    fn eval_to_string(&self, term: &SmtTerm) -> anyhow::Result<String> {
        if !self.model_captured {
            anyhow::bail!("CVC5 model values are only available after model capture");
        }
        if let Some(value) = self.model_value_cache.get(term) {
            return Ok(value.text.clone());
        }
        let cvc5_term = self.convert_term(term)?;
        Ok(normalize_model_value(
            self.solver.get_value(cvc5_term)?.to_string(),
        ))
    }

    fn eval_partial(&self, term: &SmtTerm) -> anyhow::Result<super::api::ModelEvaluation> {
        anyhow::ensure!(self.model_captured, "no captured model");
        use super::api::ModelEvaluation::{Known, Undetermined};
        if let Some(value) = self.model_value_cache.get(term) {
            return Ok(Known(value.text.clone()));
        }
        let Some(value) = self.rewrite_observed(term)? else {
            return Ok(Undetermined);
        };
        if value.is_boolean_value()
            || value.is_integer_value()
            || value.is_real_value()
            || value.is_bv_value()
            || value.is_uninterpreted_sort_value()
        {
            Ok(Known(normalize_model_value(value.to_string())))
        } else {
            Ok(Undetermined)
        }
    }

    fn model_to_string(&self) -> anyhow::Result<String> {
        if !self.model_captured {
            return Ok("<no model>".to_string());
        }
        Ok("<CVC5 model dump is not implemented in Phase 4>".to_string())
    }

    fn get_solver_statistics(&self) -> SolverStatistics {
        self.solver_statistics.clone()
    }

    fn statistics_ref(&self) -> &SolverStatistics {
        &self.solver_statistics
    }

    fn get_reason_unknown(&self) -> Option<String> {
        self.reason_unknown.clone()
    }

    fn get_unsat_core(&self) -> anyhow::Result<Vec<String>> {
        if self.last_result != Some(SolverCheckResult::Unsat) {
            return Ok(vec![]);
        }
        Ok(self.unsat_core_cache.clone())
    }

    fn to_smt2_string(&self) -> anyhow::Result<String> {
        anyhow::bail!("CVC5 solver SMT2 dumping is not implemented in Phase 4")
    }
}

impl SolverCheckResult {
    fn from_cvc5(result: &cvc5::SmtResult) -> Self {
        if result.is_sat() {
            SolverCheckResult::Sat
        } else if result.is_unsat() {
            SolverCheckResult::Unsat
        } else {
            SolverCheckResult::Unknown
        }
    }
}

fn indexed_identifier_parts(qual_identifier: &QualIdentifier) -> Option<(&str, &[Index])> {
    match qual_identifier {
        QualIdentifier::Simple {
            identifier: Identifier::Indexed { symbol, indices },
        }
        | QualIdentifier::Sorted {
            identifier: Identifier::Indexed { symbol, indices },
            ..
        } => Some((&symbol.0, indices)),
        _ => None,
    }
}

fn single_numeral_index(context: &str, indices: &[Index]) -> anyhow::Result<u32> {
    if indices.len() != 1 {
        anyhow::bail!("{context} expects exactly one numeric index");
    }
    numeral_index(context, &indices[0])
}

fn numeral_index(context: &str, index: &Index) -> anyhow::Result<u32> {
    match index {
        Index::Numeral(value) => value
            .to_string()
            .parse::<u32>()
            .map_err(|error| anyhow::anyhow!("{context} index is not a u32: {error}")),
        Index::Symbol(symbol) => anyhow::bail!("{context} index must be numeric: {symbol}"),
    }
}

fn normalize_model_value(value: String) -> String {
    let stripped = strip_smtlib_ascription(value.trim())
        .unwrap_or_else(|| value.trim())
        .to_string();
    sanitize_cvc5_generated_symbols(&stripped)
}

fn strip_smtlib_ascription(input: &str) -> Option<&str> {
    let inner = input.strip_prefix("(as ")?.strip_suffix(')')?.trim();
    let (term, rest) = split_first_s_expr(inner)?;
    if rest.trim().is_empty() {
        None
    } else {
        Some(term)
    }
}

fn split_first_s_expr(input: &str) -> Option<(&str, &str)> {
    let trimmed = input.trim_start();
    if trimmed.is_empty() {
        return None;
    }

    if !trimmed.starts_with('(') {
        let end = trimmed
            .char_indices()
            .find_map(|(idx, ch)| ch.is_whitespace().then_some(idx))
            .unwrap_or(trimmed.len());
        return Some((&trimmed[..end], &trimmed[end..]));
    }

    let mut depth = 0usize;
    for (idx, ch) in trimmed.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    let end = idx + ch.len_utf8();
                    return Some((&trimmed[..end], &trimmed[end..]));
                }
            }
            _ => {}
        }
    }

    None
}

fn sanitize_cvc5_generated_symbols(input: &str) -> String {
    let mut result = String::with_capacity(input.len());
    let mut at_token_start = true;

    for ch in input.chars() {
        if ch == '@' && at_token_start {
            result.push_str("cvc5_");
        } else {
            result.push(ch);
        }

        at_token_start = ch.is_whitespace() || ch == '(';
    }

    result
}

fn identifier_name(identifier: &Identifier) -> String {
    match identifier {
        Identifier::Simple { symbol } => symbol.0.clone(),
        Identifier::Indexed { symbol, indices } => {
            format!(
                "{}{}",
                symbol.0,
                indices
                    .iter()
                    .map(|index| format!("_{index}"))
                    .collect::<String>()
            )
        }
    }
}

fn attribute_value_to_option_string(
    value: &AttributeValue<Constant, Symbol, smt2parser::concrete::SExpr>,
) -> Option<String> {
    match value {
        AttributeValue::Constant(Constant::String(value)) => Some(value.clone()),
        AttributeValue::Constant(Constant::Numeral(value)) => Some(value.to_string()),
        AttributeValue::Symbol(symbol) => Some(symbol.0.clone()),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use smt2parser::concrete::{Command, Identifier, QualIdentifier, Sort, Symbol, Term};
    use smt2parser::visitors::Index;

    use super::*;

    fn int_sort() -> Sort {
        Sort::Simple {
            identifier: Identifier::Simple {
                symbol: Symbol("Int".to_string()),
            },
        }
    }

    fn bool_sort() -> Sort {
        Sort::Simple {
            identifier: Identifier::Simple {
                symbol: Symbol("Bool".to_string()),
            },
        }
    }

    fn bitvec_sort(width: u32) -> Sort {
        Sort::Simple {
            identifier: Identifier::Indexed {
                symbol: Symbol("BitVec".to_string()),
                indices: vec![Index::Numeral(width.into())],
            },
        }
    }

    fn array_sort(index: Sort, value: Sort) -> Sort {
        Sort::Parameterized {
            identifier: Identifier::Simple {
                symbol: Symbol("Array".to_string()),
            },
            parameters: vec![index, value],
        }
    }

    fn symbol_term(name: &str) -> Term {
        Term::QualIdentifier(QualIdentifier::simple(name))
    }

    fn app(name: &str, args: Vec<Term>) -> Term {
        Term::Application {
            qual_identifier: QualIdentifier::simple(name),
            arguments: args,
        }
    }

    fn parsed_term(term: &str) -> Term {
        term.parse::<Term>().unwrap()
    }

    #[test]
    fn cvc5_aliases_common_statistics() {
        let mut stats = SolverStatistics::new();
        stats.insert("sat::conflicts".to_string(), StatisticsValue::UInt(7));
        stats.insert("sat::decisions".to_string(), StatisticsValue::UInt(9));
        stats.insert("sat::propagations".to_string(), StatisticsValue::UInt(13));
        stats.insert("sat::starts".to_string(), StatisticsValue::UInt(3));
        stats.insert(
            "Instantiate::Instantiations_Total".to_string(),
            StatisticsValue::UInt(5),
        );
        stats.insert(
            "theory::arrays::inferencesFact::ARRAYS_READ_OVER_WRITE_1".to_string(),
            StatisticsValue::UInt(2),
        );
        stats.insert(
            "theory::arrays::number of Row lemmas".to_string(),
            StatisticsValue::UInt(11),
        );
        stats.insert(
            "resource::steps::inference-id::ARRAYS_READ_OVER_WRITE".to_string(),
            StatisticsValue::UInt(23),
        );
        stats.insert(
            "theory::arrays::number of Ext lemmas".to_string(),
            StatisticsValue::UInt(17),
        );

        alias_cvc5_statistics(&mut stats);

        assert_eq!(stats.get_f64("conflicts"), Some(7.0));
        assert_eq!(stats.get_f64("decisions"), Some(9.0));
        assert_eq!(stats.get_f64("propagations"), Some(13.0));
        assert_eq!(stats.get_f64("restarts"), Some(2.0));
        assert_eq!(stats.get_f64("quant instantiations"), Some(5.0));
        assert_eq!(stats.get_f64("array ax1"), Some(2.0));
        assert_eq!(stats.get_f64("array ax2"), Some(23.0));
        assert_eq!(stats.get_f64("array ext ax"), Some(17.0));
    }

    #[test]
    fn mbqi_adds_to_e_matching_and_is_recorded_for_replay() {
        for arrays_exp in [false, true] {
            let backend = Cvc5SolverBackend::new("AUF", arrays_exp).unwrap();
            let recorded = backend.solver_parameters();
            for option in ["mbqi", "e-matching"] {
                assert_eq!(backend.solver.get_option(option).unwrap(), "true");
                assert_eq!(recorded[option], "true");
            }
        }
    }

    #[test]
    fn cvc5_solves_simple_lia_sat() {
        let mut solver = Cvc5SolverBackend::new("QF_LIA", true).unwrap();
        solver
            .accept_command(&Command::DeclareConst {
                symbol: Symbol("x".to_string()),
                sort: int_sort(),
            })
            .unwrap();
        solver
            .assert_term(&app(
                ">",
                vec![symbol_term("x"), "0".parse::<Term>().unwrap()],
            ))
            .unwrap();
        assert_eq!(solver.check_sat(), SolverCheckResult::Sat);
        assert!(!solver.has_model());
        let x = symbol_term("x");
        solver.capture_model(std::slice::from_ref(&x)).unwrap();
        assert!(!solver.eval_to_string(&x).unwrap().is_empty());
    }

    #[test]
    fn partial_evaluation_reuses_only_current_model_observations_after_pop() {
        use crate::solver::api::ModelEvaluation::{Known, Undetermined};

        let mut solver = Cvc5SolverBackend::new("ALL", true).unwrap();
        for variable in ["x", "y", "unseen"] {
            solver
                .accept_command(&Command::DeclareConst {
                    symbol: Symbol(variable.into()),
                    sort: int_sort(),
                })
                .unwrap();
        }
        solver
            .accept_command(&Command::DeclareFun {
                symbol: Symbol("f".into()),
                parameters: vec![int_sort()],
                sort: int_sort(),
            })
            .unwrap();
        let captured = ["x", "y", "(f x)"].map(parsed_term);
        for (argument, result) in [(1, 7), (2, 9)] {
            solver.push();
            let constraint = format!("(and (= x {argument}) (= y x) (= (f x) {result}))");
            solver.assert_term(&parsed_term(&constraint)).unwrap();
            assert_eq!(solver.check_sat(), SolverCheckResult::Sat);
            assert!(solver.eval_partial(&parsed_term("(f y)")).is_err());
            solver.capture_model(&captured).unwrap();
            solver.pop(1);
            let eval = |term| solver.eval_partial(&parsed_term(term)).unwrap();
            assert_eq!(eval("(f (+ y 0))"), Known(result.to_string()));
            assert_eq!(eval("(f (+ y 1))"), Undetermined);
            assert_eq!(eval("unseen"), Undetermined);
            assert_eq!(eval("(or (= x y) (= unseen 0))"), Known("true".into()));
            assert_eq!(
                eval("(select (store ((as const (Array Int Int)) 0) x 4) y)"),
                Known("4".into())
            );
        }
    }

    #[test]
    fn cvc5_solves_simple_lia_unsat() {
        let mut solver = Cvc5SolverBackend::new("QF_LIA", true).unwrap();
        solver
            .accept_command(&Command::DeclareConst {
                symbol: Symbol("x".to_string()),
                sort: int_sort(),
            })
            .unwrap();
        solver
            .assert_term(&app(
                ">",
                vec![symbol_term("x"), "0".parse::<Term>().unwrap()],
            ))
            .unwrap();
        solver
            .assert_term(&app(
                "<=",
                vec![symbol_term("x"), "0".parse::<Term>().unwrap()],
            ))
            .unwrap();
        assert_eq!(solver.check_sat(), SolverCheckResult::Unsat);
    }

    #[test]
    fn cvc5_records_native_sat_statistics() {
        let mut solver = Cvc5SolverBackend::new("QF_UF", true).unwrap();
        for name in [
            "p11", "p12", "p13", "p21", "p22", "p23", "p31", "p32", "p33", "p41", "p42", "p43",
        ] {
            solver
                .accept_command(&Command::DeclareConst {
                    symbol: Symbol(name.to_string()),
                    sort: bool_sort(),
                })
                .unwrap();
        }

        solver
            .assert_term(&parsed_term(
                "(and (or p11 p12 p13) (or p21 p22 p23) (or p31 p32 p33) (or p41 p42 p43))",
            ))
            .unwrap();
        solver
            .assert_term(&parsed_term(
                "(and (or (not p11) (not p21)) (or (not p11) (not p31)) (or (not p11) (not p41)) (or (not p21) (not p31)) (or (not p21) (not p41)) (or (not p31) (not p41)))",
            ))
            .unwrap();
        solver
            .assert_term(&parsed_term(
                "(and (or (not p12) (not p22)) (or (not p12) (not p32)) (or (not p12) (not p42)) (or (not p22) (not p32)) (or (not p22) (not p42)) (or (not p32) (not p42)))",
            ))
            .unwrap();
        solver
            .assert_term(&parsed_term(
                "(and (or (not p13) (not p23)) (or (not p13) (not p33)) (or (not p13) (not p43)) (or (not p23) (not p33)) (or (not p23) (not p43)) (or (not p33) (not p43)))",
            ))
            .unwrap();

        assert_eq!(
            solver.check_sat_and_record_statistics(),
            SolverCheckResult::Unsat
        );
        let stats = solver.get_solver_statistics();
        assert!(stats.get_f64("sat::conflicts").unwrap_or_default() > 0.0);
        assert!(stats.get_f64("conflicts").unwrap_or_default() > 0.0);
        assert!(stats.get_f64("decisions").unwrap_or_default() > 0.0);
        assert!(stats.get_f64("propagations").unwrap_or_default() > 0.0);
        assert!(stats.get_f64("solver_time").unwrap_or_default() > 0.0);
    }

    #[test]
    fn cvc5_solves_native_array_select_store() {
        let mut solver = Cvc5SolverBackend::new("ALL", true).unwrap();
        for (name, sort) in [
            ("arr", array_sort(int_sort(), int_sort())),
            ("idx", int_sort()),
            ("val", int_sort()),
        ] {
            solver
                .accept_command(&Command::DeclareConst {
                    symbol: Symbol(name.to_string()),
                    sort,
                })
                .unwrap();
        }

        solver
            .assert_term(&parsed_term(
                "(not (= (select (store arr idx val) idx) val))",
            ))
            .unwrap();
        assert_eq!(solver.check_sat(), SolverCheckResult::Unsat);
    }

    #[test]
    fn cvc5_records_array_axiom_statistics() {
        let mut solver = Cvc5SolverBackend::new("QF_AUFLIA", true).unwrap();
        for (name, sort) in [
            ("arr", array_sort(int_sort(), int_sort())),
            ("i", int_sort()),
            ("j", int_sort()),
            ("val", int_sort()),
        ] {
            solver
                .accept_command(&Command::DeclareConst {
                    symbol: Symbol(name.to_string()),
                    sort,
                })
                .unwrap();
        }

        solver.assert_term(&parsed_term("(not (= i j))")).unwrap();
        solver
            .assert_term(&parsed_term(
                "(not (= (select (store arr i val) j) (select arr j)))",
            ))
            .unwrap();

        assert_eq!(
            solver.check_sat_and_record_statistics(),
            SolverCheckResult::Unsat
        );
        let stats = solver.get_solver_statistics();
        assert!(stats.get_f64("array ax1").unwrap_or_default() > 0.0);
        assert!(stats.get_f64("array ax2").unwrap_or_default() > 0.0);
        assert!(
            stats
                .get_f64("theory::arrays::inferencesLemma::ARRAYS_READ_OVER_WRITE")
                .unwrap_or_default()
                > 0.0
        );
    }

    #[test]
    fn cvc5_solves_array_bitvector_select_store() {
        let mut solver = Cvc5SolverBackend::new("ALL", true).unwrap();
        for (name, sort) in [
            ("arr", array_sort(bitvec_sort(5), bitvec_sort(32))),
            ("idx", bitvec_sort(5)),
            ("val", bitvec_sort(32)),
        ] {
            solver
                .accept_command(&Command::DeclareConst {
                    symbol: Symbol(name.to_string()),
                    sort,
                })
                .unwrap();
        }

        solver
            .assert_term(&parsed_term(
                "(not (= (select (store arr idx val) idx) val))",
            ))
            .unwrap();
        assert_eq!(solver.check_sat(), SolverCheckResult::Unsat);
    }

    #[test]
    fn cvc5_solves_bitvector_literals_and_indexed_ops() {
        let mut solver = Cvc5SolverBackend::new("ALL", true).unwrap();
        for term in [
            "(= ((_ extract 3 0) #x2a) (_ bv10 4))",
            "(= ((_ zero_extend 4) (_ bv15 4)) (_ bv15 8))",
            "(= ((_ sign_extend 4) (_ bv15 4)) (_ bv255 8))",
            "(= (concat (_ bv10 4) (_ bv5 4)) (_ bv165 8))",
            "(= (bvand (_ bv15 4) (_ bv10 4)) (_ bv10 4))",
            "(= (bvor (_ bv1 4) (_ bv2 4) (_ bv4 4)) (_ bv7 4))",
            "(= (bvadd (_ bv1 8) (_ bv2 8) (_ bv3 8)) (_ bv6 8))",
        ] {
            solver.assert_term(&parsed_term(term)).unwrap();
        }

        assert_eq!(solver.check_sat(), SolverCheckResult::Sat);
    }

    #[test]
    fn cvc5_solves_constant_array() {
        let mut solver = Cvc5SolverBackend::new("ALL", true).unwrap();
        solver
            .assert_term(&parsed_term(
                "(not (= (select ((as const (Array Int Int)) 7) 0) 7))",
            ))
            .unwrap();
        assert_eq!(solver.check_sat(), SolverCheckResult::Unsat);
    }

    #[test]
    fn cvc5_solves_forall_assertion() {
        let mut solver = Cvc5SolverBackend::new("ALL", true).unwrap();
        solver
            .assert_term(&parsed_term("(forall ((x Int)) (= x x))"))
            .unwrap();
        assert_eq!(solver.check_sat(), SolverCheckResult::Sat);
    }

    #[test]
    fn cvc5_solves_nested_existential_assertion() {
        let mut solver = Cvc5SolverBackend::new("ALL", true).unwrap();
        solver
            .assert_term(&parsed_term(
                "(not (forall ((x Int)) (exists ((y Int)) (= x y))))",
            ))
            .unwrap();
        assert_eq!(solver.check_sat(), SolverCheckResult::Unsat);
    }

    #[test]
    fn cvc5_recovers_tracked_unsat_core_labels() {
        let mut solver: Box<dyn YardbirdSolver> =
            Box::new(Cvc5SolverBackend::new("QF_LIA", true).unwrap());
        solver
            .accept_command(&Command::DeclareConst {
                symbol: Symbol("x".to_string()),
                sort: int_sort(),
            })
            .unwrap();

        solver
            .assert_tracked_instantiation(
                "positive_inst",
                &app(">", vec![symbol_term("x"), parsed_term("0")]),
            )
            .unwrap();
        solver
            .assert_tracked_instantiation(
                "nonpositive_inst",
                &app("<=", vec![symbol_term("x"), parsed_term("0")]),
            )
            .unwrap();

        solver.push();
        assert_eq!(solver.check_sat(), SolverCheckResult::Unsat);
        assert!(solver.get_unsat_core().unwrap().is_empty());
        solver.capture_unsat_core().unwrap();
        solver.pop(1);
        let core = solver.get_unsat_core().unwrap();
        assert!(core.contains(&"positive_inst".to_string()));
        assert!(core.contains(&"nonpositive_inst".to_string()));
    }

    #[test]
    fn cvc5_unsat_core_is_empty_outside_unsat_mode() {
        let mut solver: Box<dyn YardbirdSolver> =
            Box::new(Cvc5SolverBackend::new("QF_LIA", true).unwrap());
        solver
            .accept_command(&Command::DeclareConst {
                symbol: Symbol("x".to_string()),
                sort: int_sort(),
            })
            .unwrap();
        solver
            .assert_tracked_instantiation(
                "positive_inst",
                &app(">", vec![symbol_term("x"), parsed_term("0")]),
            )
            .unwrap();

        assert_eq!(solver.check_sat(), SolverCheckResult::Sat);
        assert!(!solver.has_model());
        assert!(solver.get_unsat_core().unwrap().is_empty());
    }

    #[test]
    fn cvc5_preserves_model_values_across_pop() {
        let mut solver = Cvc5SolverBackend::new("QF_LIA", true).unwrap();
        let x = symbol_term("x");
        solver
            .accept_command(&Command::DeclareConst {
                symbol: Symbol("x".to_string()),
                sort: int_sort(),
            })
            .unwrap();
        solver
            .assert_term(&app("=", vec![x.clone(), parsed_term("7")]))
            .unwrap();

        solver.push();
        solver
            .assert_term(&app(">", vec![x.clone(), parsed_term("0")]))
            .unwrap();
        assert_eq!(solver.check_sat(), SolverCheckResult::Sat);
        assert!(!solver.has_model());
        solver.capture_model(std::slice::from_ref(&x)).unwrap();
        solver.pop(1);

        assert_eq!(solver.eval_to_string(&x).unwrap(), "7");
    }

    #[test]
    fn cvc5_model_value_normalization_strips_ascriptions() {
        assert_eq!(
            normalize_model_value("(as @array_0 Array_Int_Int)".to_string()),
            "cvc5_array_0"
        );
        assert_eq!(
            normalize_model_value("(as (Write Int Int @array_0 0 1) Array_Int_Int)".to_string()),
            "(Write Int Int cvc5_array_0 0 1)"
        );
        assert_eq!(normalize_model_value("a@0".to_string()), "a@0");
        assert_eq!(normalize_model_value("42".to_string()), "42");
    }
}

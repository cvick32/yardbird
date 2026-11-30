//! cvc5 rejects symbolic constant-array defaults and some write-chains
//! connecting different literal defaults. Lower their equalities before choosing
//! the VMT logic, collecting model terms, or capturing the solver transcript.
use smt2parser::{
    concrete::{Command, QualIdentifier, Sort, Symbol, SyntaxBuilder, Term},
    rewriter::Rewriter,
    vmt::VMTModel,
};

use std::collections::HashMap;

#[derive(Default)]
struct ArrayDefaults {
    builder: SyntaxBuilder,
    literals: HashMap<Sort, HashMap<Term, usize>>,
    has_arrays: bool,
}

impl Rewriter for ArrayDefaults {
    type V = SyntaxBuilder;
    type Error = smt2parser::concrete::Error;
    fn visitor(&mut self) -> &mut SyntaxBuilder {
        &mut self.builder
    }
    fn process_sort(&mut self, sort: Sort) -> Result<Sort, Self::Error> {
        self.has_arrays |= matches!(&sort, Sort::Parameterized { identifier, .. }
            if identifier.to_string() == "Array");
        Ok(sort)
    }
    fn process_term(&mut self, term: Term) -> Result<Term, Self::Error> {
        if let Some((sort, default)) = array_default(&term) {
            let values = self.literals.entry(sort.clone()).or_default();
            if !symbolic(default) {
                *values.entry(default.clone()).or_default() += 1;
            }
        }
        Ok(term)
    }
}

pub(super) fn mbqi_uses_experimental_arrays(mut commands: impl Iterator<Item = Command>) -> bool {
    let mut defaults = ArrayDefaults::default();
    let has_constant = commands.any(|command| {
        command.accept(&mut defaults).expect("valid syntax tree");
        !defaults.literals.is_empty()
    });
    has_constant || !defaults.has_arrays
}

#[derive(Default)]
struct PointwiseEquality {
    builder: SyntaxBuilder,
    changed: bool,
    native_defaults: HashMap<Sort, Term>,
}

fn array_default(term: &Term) -> Option<(&Sort, &Term)> {
    let Term::Application {
        qual_identifier: QualIdentifier::Sorted { identifier, sort },
        arguments,
    } = term
    else {
        return None;
    };
    let [value] = arguments.as_slice() else {
        return None;
    };
    (identifier.to_string() == "const").then_some((sort, value))
}

fn symbolic(term: &Term) -> bool {
    match term {
        Term::Constant(_) => false,
        Term::QualIdentifier(id) => {
            matches!(
                id,
                QualIdentifier::Simple {
                    identifier: smt2parser::concrete::Identifier::Simple { .. }
                }
            ) && !matches!(id.get_name().as_str(), "true" | "false")
        }
        other => array_default(other).is_none_or(|(_, value)| symbolic(value)),
    }
}

fn app(op: &str, arguments: Vec<Term>) -> Term {
    Term::Application {
        qual_identifier: QualIdentifier::simple(op),
        arguments,
    }
}

impl Rewriter for PointwiseEquality {
    type V = SyntaxBuilder;
    type Error = smt2parser::concrete::Error;
    fn visitor(&mut self) -> &mut SyntaxBuilder {
        &mut self.builder
    }
    fn process_term(&mut self, term: Term) -> Result<Term, Self::Error> {
        let Term::Application {
            qual_identifier,
            arguments,
        } = &term
        else {
            return Ok(term);
        };
        let [left, right] = arguments.as_slice() else {
            return Ok(term);
        };
        if qual_identifier.get_name() != "=" {
            return Ok(term);
        }
        for (array, constant) in [(left, right), (right, left)] {
            let Some((sort, default)) = array_default(constant) else {
                continue;
            };
            if !symbolic(default)
                && self
                    .native_defaults
                    .get(sort)
                    .is_none_or(|native| native == default)
            {
                continue;
            }
            let Sort::Parameterized {
                identifier,
                parameters,
            } = sort
            else {
                continue;
            };
            if identifier.to_string() != "Array" || parameters.len() != 2 {
                continue;
            }
            self.changed = true;
            if let Some((other_sort, other_default)) = array_default(array) {
                if other_sort == sort {
                    return self
                        .process_term(app("=", vec![other_default.clone(), default.clone()]));
                }
            }
            // Reserve every name occurring on either side, including outer
            // variables referenced here under a let or quantifier.
            let source = term.to_string();
            let mut index = "yardbird_const_index".to_owned();
            while source.contains(&index) {
                index.push('_');
            }
            let read = app(
                "select",
                vec![
                    array.clone(),
                    Term::QualIdentifier(QualIdentifier::simple(&index)),
                ],
            );
            return Ok(Term::Forall {
                vars: vec![(Symbol(index), parameters[0].clone())],
                term: Box::new(self.process_term(app("=", vec![read, default.clone()]))?),
            });
        }
        Ok(term)
    }
}

pub(crate) fn prepare_model(model: VMTModel) -> anyhow::Result<VMTModel> {
    let commands = model.as_commands();
    let mut defaults = ArrayDefaults::default();
    for command in &commands {
        command
            .clone()
            .accept(&mut defaults)
            .map_err(|e| anyhow::anyhow!("{e}"))?;
    }
    if defaults.literals.is_empty() {
        return Ok(model);
    }
    let mut pass = PointwiseEquality {
        // Keep the most frequent literal native. This avoids a write-chain
        // between two native defaults with fewer added quantifiers. Use a
        // stable tie-break so identical input produces identical solver terms.
        native_defaults: defaults
            .literals
            .into_iter()
            .filter(|(_, values)| values.len() > 1)
            .map(|(sort, values)| {
                let (native, _) = values
                    .into_iter()
                    .max_by_key(|(value, count)| (*count, std::cmp::Reverse(value.to_string())))
                    .expect("multiple literal defaults");
                (sort, native)
            })
            .collect(),
        ..Default::default()
    };
    let commands = commands
        .into_iter()
        .map(|c| c.accept(&mut pass))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| anyhow::anyhow!("{e}"))?;
    if pass.changed {
        Ok(VMTModel::checked_from(commands)?)
    } else {
        Ok(model)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn symbolic_defaults_preserve_scope_and_literal_defaults_stay_native() {
        let rewrite = |input: &str| {
            let term: Term = input.parse().unwrap();
            term.accept(&mut PointwiseEquality::default())
                .unwrap()
                .to_string()
        };
        assert_eq!(rewrite("(forall ((yardbird_const_index Int)) (= ((as const (Array Int Int)) yardbird_const_index) a))"),
            "(forall ((yardbird_const_index Int)) (forall ((yardbird_const_index_ Int)) (= (select a yardbird_const_index_) yardbird_const_index)))");
        assert_eq!(
            rewrite("(= a ((as const (Array Int (Array Int Int))) ((as const (Array Int Int)) v)))"),
            "(forall ((yardbird_const_index Int)) (forall ((yardbird_const_index_ Int)) (= (select (select a yardbird_const_index) yardbird_const_index_) v)))"
        );
        assert_eq!(
            rewrite("(= a ((as const (Array Int Int)) 4))"),
            "(= a ((as const (Array Int Int)) 4))"
        );
        assert_eq!(
            rewrite("(= ((as const (Array Int Int)) x) ((as const (Array Int Int)) y))"),
            "(= x y)"
        );
    }
}

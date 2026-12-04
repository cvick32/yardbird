use smt2parser::{concrete::SyntaxBuilder, vmt::VMTModel, CommandStream};
use std::cmp::Ordering;
use yardbird::auxiliary_synthesis::{
    AuxRefinementRetention, AuxSynthesisConfig, ConditionalHistory, GuardPolicy,
    PredicateRelevancePolicy, SynthesisTrigger,
};
use yardbird::instance_installation::full_unroll::FullUnrollStrategy;
use yardbird::policy::instance_selection::InstantiationRanker;
use yardbird::policy::term_selection::array::{AdaptiveArrayCost, ArrayBMCCost};
use yardbird::rule_matching::candidate::{InstantiationCandidate, InstantiationGrounding};
use yardbird::rule_matching::candidate_builder::ArtifactCapture;
use yardbird::rule_matching::scope::CandidateScope;
use yardbird::strategies::{Abstract, ConcreteArrayZ3, ProofStrategy};
use yardbird::{Driver, Error, SolverBackend};

/// Freeze the pre-ablation ordering so these tests exercise synthesis rather
/// than whichever ordinary refinement the default ranker currently prefers.
#[derive(Clone, Copy, Debug)]
struct AuxiliaryFixtureRanker;

impl InstantiationRanker for AuxiliaryFixtureRanker {
    fn clone_box(&self) -> Box<dyn InstantiationRanker> {
        Box::new(*self)
    }

    fn compare(&self, left: &InstantiationCandidate, right: &InstantiationCandidate) -> Ordering {
        let left_is_derived = left.grounding == InstantiationGrounding::Derived;
        let right_is_derived = right.grounding == InstantiationGrounding::Derived;
        left_is_derived
            .cmp(&right_is_derived)
            .then_with(|| left.cost.cmp(&right.cost))
            .then_with(|| {
                left.expression
                    .to_string()
                    .cmp(&right.expression.to_string())
            })
    }

    fn requires_source_provenance(&self) -> bool {
        true
    }

    fn is_eligible(&self, candidate: &InstantiationCandidate, scope: CandidateScope) -> bool {
        scope != CandidateScope::SourceGroundedOnly
            || candidate.grounding == InstantiationGrounding::SourceGrounded
    }
}

fn parse_vmt(property: &str) -> VMTModel {
    let input = format!(
        r#"
        (declare-fun a () (Array Int Int))
        (declare-fun a_next () (Array Int Int))
        (define-fun .a () (Array Int Int) (! a :next a_next))

        (define-fun init () Bool (! true :init true))
        (define-fun transition () Bool (! (= a_next a) :trans true))
        (define-fun property () Bool (! {property} :invar-property 0))
        "#
    );
    let commands = CommandStream::new(input.as_bytes(), SyntaxBuilder, None)
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    VMTModel::checked_from(commands).unwrap()
}

fn check_abstract_model(
    model: VMTModel,
    depth: u16,
) -> yardbird::Result<yardbird::ProofLoopResult> {
    check_abstract_model_with_aux(model, depth, AuxSynthesisConfig::default())
}

fn check_abstract_model_with_aux(
    model: VMTModel,
    depth: u16,
    aux_config: AuxSynthesisConfig,
) -> yardbird::Result<yardbird::ProofLoopResult> {
    let aux_enabled = !aux_config.is_off();
    let mut driver = Driver::new(
        model,
        Box::new(FullUnrollStrategy::new()),
        SolverBackend::Z3,
    );
    if aux_enabled {
        driver.add_extension(ConditionalHistory::<ArrayBMCCost>::new(aux_config, ()));
    }
    let policy = yardbird::YardbirdPolicy::new(());
    let policy = if aux_enabled {
        policy.with_instantiation_ranker(Box::new(AuxiliaryFixtureRanker))
    } else {
        policy
    };
    // These synthesis fixtures assert exact instances and validation counts.
    // Pin their historical solver-query mode along with AuxiliaryFixtureRanker;
    // assumptions can choose a different valid refinement trace.
    let property_check_mode = if aux_enabled {
        yardbird::solver::PropertyCheckMode::Scoped
    } else {
        yardbird::solver::PropertyCheckMode::default()
    };
    let strategy = Abstract::<ArrayBMCCost>::new(depth, false, policy, false)
        .with_property_check_mode(property_check_mode)
        .with_artifact_capture(ArtifactCapture {
            conflicts: aux_enabled,
            ..ArtifactCapture::default()
        });
    let strategy: Box<dyn ProofStrategy<_>> = Box::new(strategy);
    driver.check_strategy(depth, strategy)
}

fn check_concrete_model(
    model: VMTModel,
    depth: u16,
) -> yardbird::Result<yardbird::ProofLoopResult> {
    let mut driver = Driver::new(
        model,
        Box::new(FullUnrollStrategy::new()),
        SolverBackend::Z3,
    );
    let strategy: Box<dyn ProofStrategy<_>> = Box::new(ConcreteArrayZ3::new(false));
    driver.check_strategy(depth, strategy)
}

fn check_adaptive_model_with_aux(
    model: VMTModel,
    depth: u16,
    aux_config: AuxSynthesisConfig,
) -> yardbird::Result<yardbird::ProofLoopResult> {
    let mut driver = Driver::new(
        model,
        Box::new(FullUnrollStrategy::new()),
        SolverBackend::Z3,
    );
    driver.add_extension(ConditionalHistory::<AdaptiveArrayCost>::new(aux_config, ()));
    let strategy: Box<dyn ProofStrategy<_>> = Box::new(
        Abstract::<AdaptiveArrayCost>::new(
            depth,
            false,
            yardbird::YardbirdPolicy::new(())
                .with_instantiation_ranker(Box::new(AuxiliaryFixtureRanker)),
            false,
        )
        .with_artifact_capture(ArtifactCapture {
            conflicts: true,
            ..ArtifactCapture::default()
        }),
    );
    driver.check_strategy(depth, strategy)
}

#[test]
fn no_refinements_trigger_a_concrete_counterexample_check() {
    let model = parse_vmt("(= (select a 0) 1)");

    assert!(matches!(
        check_abstract_model(model, 1),
        Err(Error::Counterexample)
    ));
}

#[test]
fn concrete_unsat_stall_keeps_searching_until_timeout() {
    let model = parse_vmt("(= (store a 0 (select a 0)) a)");
    let mut driver = Driver::new(
        model,
        Box::new(FullUnrollStrategy::new()),
        SolverBackend::Z3,
    )
    .with_wall_timeout(Some(std::time::Duration::from_secs(2)));
    let strategy =
        Abstract::<ArrayBMCCost>::new(1, false, yardbird::YardbirdPolicy::new(()), false);
    let result = driver.check_strategy(1, Box::new(strategy)).unwrap();
    let progress = result.run_progress.unwrap();
    assert_eq!(progress.termination_reason, "timeout");
    let total_check_secs = result
        .solver_statistics
        .get_f64("total_solver_time")
        .unwrap();
    assert!((progress.timing.unwrap().solver_check_secs - total_check_secs).abs() < 1e-9);
    assert!(!result.found_proof && !result.counterexample);
    assert_eq!(
        result
            .solver_statistics
            .get_f64("concrete_validation_checks"),
        Some(1.0)
    );
}

#[test]
fn buggy_generated_array_copy_is_confirmed_concretely() {
    let model = VMTModel::from_path("examples/counterexamples/array_copy_bug.vmt").unwrap();

    assert!(matches!(
        check_abstract_model(model, 3),
        Err(Error::Counterexample)
    ));
}

#[test]
fn german_concrete_does_not_use_integer_array_logic() {
    let model = VMTModel::from_path("examples/distributed_protocols/german/german.vmt").unwrap();

    let result = check_concrete_model(model, 2).unwrap();

    assert!(!result.counterexample);
}

#[test]
fn german_abstract_is_discharged_through_depth_eight_without_concrete_fallback() {
    let model = VMTModel::from_path("examples/distributed_protocols/german/german.vmt").unwrap();

    let result = check_abstract_model(model, 9).unwrap();

    assert!(!result.counterexample);
    assert_eq!(
        result
            .solver_statistics
            .get_f64("concrete_validation_checks"),
        Some(0.0),
        "German should be discharged by abstract refinement without concrete fallback"
    );
}

#[test]
fn abstract_herbrandization_keeps_array_sorted_witnesses_abstract() {
    let model = parse_vmt("(forall ((b (Array Int Int))) (= (select b 0) (select b 0)))");

    let result = check_abstract_model(model, 1).unwrap();

    assert!(!result.counterexample);
}

#[test]
fn true_guard_auxiliary_candidate_is_synthesized_after_concrete_validation() {
    let model = VMTModel::from_path("examples/array/array_init_increm_two_arrs_const.vmt").unwrap();
    let result = check_abstract_model_with_aux(
        model,
        6,
        AuxSynthesisConfig {
            trigger: SynthesisTrigger::NonLocal,
            guard_policy: GuardPolicy::True,
            ..AuxSynthesisConfig::default()
        },
    )
    .unwrap();

    assert_eq!(
        result
            .solver_statistics
            .get_f64("concrete_validation_checks"),
        Some(1.0)
    );
    assert_eq!(result.auxiliary_records.len(), 1);
    assert!(result.used_instances.iter().any(|term| {
        let term = term.to_string();
        term.contains("(not (= i+4 i+0))") && term.contains("(Write_Int_Int b+0 i+0")
    }));
}

#[test]
fn interpolant_guard_rejects_a_property_frame_capture() {
    let model = VMTModel::from_path("examples/array/array_init_increm_two_arrs_const.vmt").unwrap();
    let result = check_abstract_model_with_aux(
        model,
        6,
        AuxSynthesisConfig {
            trigger: SynthesisTrigger::NonLocal,
            guard_policy: GuardPolicy::Interpolant,
            ..AuxSynthesisConfig::default()
        },
    )
    .unwrap();

    assert_eq!(
        result
            .solver_statistics
            .get_f64("concrete_validation_checks"),
        Some(1.0)
    );
    assert!(result.auxiliary_records.is_empty());
    assert!(result.used_instances.iter().any(|term| {
        let term = term.to_string();
        term.contains("(not (= i+4 i+0))") && term.contains("(Write_Int_Int b+0 i+0")
    }));
}

#[test]
fn hybr_sum_matches_the_paper_capture_epoch_and_property_guard() {
    let model = VMTModel::from_path("examples/array/array_hybr_sum.vmt").unwrap();
    let result = check_adaptive_model_with_aux(
        model,
        6,
        AuxSynthesisConfig {
            trigger: SynthesisTrigger::NonLocal,
            guard_policy: GuardPolicy::Interpolant,
            ..AuxSynthesisConfig::default()
        },
    )
    .unwrap();

    assert_eq!(result.auxiliary_records.len(), 1);
    let record = &result.auxiliary_records[0];
    assert_eq!(record.capture_term, "i");
    assert_eq!(record.capture_guard, "(and (= pc 1) (<= 0 j))");
    assert_eq!(
        record.capture_mode,
        yardbird::auxiliary_synthesis::HistoryCaptureMode::LastOccurrence
    );
    let selection = record.interpolant_guard_selection.as_ref().unwrap();
    assert_eq!(selection.predicate, "(<= 0 j)");
    assert!(selection.property_overlap);
}

#[test]
fn synthesized_auxiliary_can_replace_its_source_refinement() {
    let model = VMTModel::from_path("examples/array/array_hybr_sum.vmt").unwrap();
    let result = check_adaptive_model_with_aux(
        model,
        6,
        AuxSynthesisConfig {
            trigger: SynthesisTrigger::NonLocal,
            guard_policy: GuardPolicy::Interpolant,
            refinement_retention: AuxRefinementRetention::DropSource,
            ..AuxSynthesisConfig::default()
        },
    )
    .unwrap();

    assert_eq!(result.auxiliary_records.len(), 1);
    assert!(result.used_instances.iter().all(|term| {
        let term = term.to_string();
        !term.contains("(not (= i+2 i+0))")
    }));
}

#[test]
fn capture_aligned_predicate_policy_installs_a_scalar_phase_guard() {
    let model = VMTModel::from_path("examples/array/array_two_counters_sum.vmt").unwrap();
    let result = check_abstract_model_with_aux(
        model,
        6,
        AuxSynthesisConfig {
            trigger: SynthesisTrigger::NonLocal,
            guard_policy: GuardPolicy::Interpolant,
            predicate_relevance: PredicateRelevancePolicy::CaptureAligned,
            ..AuxSynthesisConfig::default()
        },
    )
    .unwrap();

    assert_eq!(result.auxiliary_records.len(), 1);
    let selection = result.auxiliary_records[0]
        .interpolant_guard_selection
        .as_ref()
        .unwrap();
    assert!(selection.predicate.contains('i'));
    assert!(!selection.predicate.contains("Read_"));
    assert_eq!(selection.relevance, "capture_scalar");
    assert!(!selection.property_overlap);
}

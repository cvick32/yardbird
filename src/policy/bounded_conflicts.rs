//! Reserve one bounded conflict-search turn after a productive refinement pass.
//! The allowance can expose exact tuples; ordinary matching keeps rule rotation.
//! Both paths use the configured term costs and instance ranker.
use super::effort::*;
use crate::theories::array::array_egraph_builder::ArrayEGraphBuilder;

pub struct BoundedConflictsEffort {
    ordinary: DefaultEffort,
    allowance: WorkAllowance,
    attempted_model: Option<u64>,
    active: bool,
    page_used: bool,
}

impl BoundedConflictsEffort {
    pub fn new(ordinary: DefaultEffort, allowance: WorkAllowance) -> Self {
        allowance
            .validate()
            .expect("valid conflict follow-up allowance");
        Self {
            ordinary,
            allowance,
            attempted_model: None,
            active: false,
            page_used: false,
        }
    }
}

impl ProofEffort for BoundedConflictsEffort {
    fn choose(&mut self, context: &EffortContext<'_>) -> EffortDecision {
        let decision = self.ordinary.choose(context);
        if matches!(decision, EffortDecision::ReturnToDriver)
            && context.pending_instances > 0
            && self.attempted_model != Some(context.model)
        {
            if let Some(operation) = context
                .operations
                .iter()
                .find(|operation| operation.kind == OperationKind::Binder(SearchPhase::Conflicts))
            {
                self.attempted_model = Some(context.model);
                self.active = true;
                self.page_used = false;
                return EffortDecision::Execute {
                    operation: operation.id,
                    allowance: self.allowance,
                };
            }
        }
        decision
    }

    fn choose_binder_rule(&mut self, context: &BinderEffortContext<'_>) -> Option<usize> {
        if self.active && self.page_used {
            return None;
        }
        self.ordinary.choose_binder_rule(context)
    }

    fn observe(&mut self, event: &EffortEvent<'_>) {
        match event {
            EffortEvent::NewProblem => {
                self.attempted_model = None;
                self.active = false;
                self.page_used = false;
            }
            EffortEvent::BinderPage { .. } if self.active => self.page_used = true,
            EffortEvent::Completed { .. } if self.active => {
                // The wrapped policy already decided to return. Do not advance
                // its ordinary stage in response to this supplemental page.
                self.active = false;
                return;
            }
            _ => {}
        }
        self.ordinary.observe(event);
    }

    fn uses_countermodel_refinement(&self) -> bool {
        self.ordinary.uses_countermodel_refinement()
    }
    fn egraph_builder(&self) -> Box<dyn ArrayEGraphBuilder> {
        self.ordinary.egraph_builder()
    }
    fn requires_property_cone(&self) -> bool {
        self.ordinary.requires_property_cone()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn productive_pass_gets_one_bounded_page_and_rotates_rules_across_models() {
        let allowance = WorkAllowance {
            binder_page_size: 12,
            winners: 3,
            ..Default::default()
        };
        let mut policy = BoundedConflictsEffort::new(DefaultEffort::default(), allowance);
        let pending = vec![(0, "first".into()), (1, "second".into())];
        let background_rules = HashSet::new();
        for (model, expected_rule) in [(1, 0), (2, 1)] {
            policy.observe(&EffortEvent::BeginPass {
                model,
                depth: 8,
                refinement_step: 0,
            });
            policy.observe(&EffortEvent::Completed {
                operation: OperationKind::CountermodelCandidates,
                report: &WorkReport {
                    selected: 1,
                    ..Default::default()
                },
            });
            let operations = vec![EffortOperation {
                id: OperationId {
                    model,
                    offer: 1,
                    index: 0,
                },
                kind: OperationKind::Binder(SearchPhase::Conflicts),
                description: String::new(),
            }];
            let context = EffortContext {
                model,
                graph_version: 0,
                depth: 8,
                refinement_step: 0,
                pending_instances: 1,
                operations: &operations,
            };
            let EffortDecision::Execute {
                allowance: actual, ..
            } = policy.choose(&context)
            else {
                panic!("productive search must not starve the conflict page");
            };
            assert_eq!(actual, allowance);
            let binder_context = BinderEffortContext {
                phase: SearchPhase::Conflicts,
                pending_rules: &pending,
                rule_count: 2,
                background_rules: &background_rules,
            };
            assert_eq!(
                policy.choose_binder_rule(&binder_context),
                Some(expected_rule)
            );
            policy.observe(&EffortEvent::BinderPage {
                phase: SearchPhase::Conflicts,
                rule: expected_rule,
                rule_count: 2,
                report: &WorkReport::default(),
            });
            assert_eq!(policy.choose_binder_rule(&binder_context), None);
            policy.observe(&EffortEvent::Completed {
                operation: OperationKind::Binder(SearchPhase::Conflicts),
                report: &WorkReport::default(),
            });
            assert!(matches!(
                policy.choose(&context),
                EffortDecision::ReturnToDriver
            ));
        }
    }
}

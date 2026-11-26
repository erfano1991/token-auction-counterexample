import TokenAuction
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List Name := [
    ``TokenAuction.robust_two_tokens,
    ``TokenAuction.prefer_closed,
    ``TokenAuction.prefer_antisymm,
    ``TokenAuction.prefer_refl,
    ``TokenAuction.prefer_trans,
    ``TokenAuction.smooth_on_bids,
    ``TokenAuction.mechanism_admissible,
    ``TokenAuction.two_token_revelation_fails,
    ``TokenAuction.token_payment_realization,
    ``TokenAuction.concrete_prices,
    ``TokenAuction.opponent_rate_specialization,
    ``TokenAuction.priced_inputs,
    ``TokenAuction.countable_exceptions,
    ``TokenAuction.representation_iff,
    ``TokenAuction.score_difference,
    ``TokenAuction.score_strict,
    ``TokenAuction.label_lt_of_score_lt,
    ``TokenAuction.reciprocal_labels_separated,
    ``TokenAuction.separated_pairs_countable,
    ``TokenAuction.exceptions_open,
    ``TokenAuction.reciprocal_rate_necessary,
    ``TokenAuction.fold_range,
    ``TokenAuction.fold_fiber,
    ``TokenAuction.fold_not_injective,
    ``TokenAuction.fold_preserves,
    ``TokenAuction.Paper.robust_iff_mass,
    ``TokenAuction.Paper.robust_closed,
    ``TokenAuction.Paper.robust_partial_order,
    ``TokenAuction.Paper.vector_equivalence_iff,
    ``TokenAuction.Paper.monotone_iff,
    ``TokenAuction.Paper.input_conditions_iff,
    ``TokenAuction.Paper.example_inputs,
    ``TokenAuction.Paper.real_bid_claim_fails,
    ``TokenAuction.Paper.hasRepresentation_iff_scalar,
    ``TokenAuction.Paper.rate_criterion,
    ``TokenAuction.Paper.rate_criterion_extended,
    ``TokenAuction.AdditionalChecks.smooth_open_extension,
    ``TokenAuction.AdditionalChecks.displayed_bids,
    ``TokenAuction.AdditionalChecks.single_slice_obstruction,
    ``TokenAuction.AdditionalChecks.boundary_fibers,
    ``TokenAuction.AdditionalChecks.capped_outcome_and_prices,
    ``TokenAuction.AdditionalChecks.arbitrary_endpoint_rate,
    ``TokenAuction.AdditionalChecks.subtype_rate_criterion,
    ``TokenAuction.AdditionalChecks.example_rates]
  for root in roots do
    let dependencies ← Lean.collectAxioms root
    for dependency in dependencies do
      unless allowed.contains dependency do
        throwError "{root} depends on unexpected axiom {dependency}"
    logInfo m!"{root}: {dependencies.toList}"

#print axioms TokenAuction.representation_iff
#print axioms TokenAuction.Paper.real_bid_claim_fails
#print axioms TokenAuction.Paper.rate_criterion
#print axioms TokenAuction.Paper.rate_criterion_extended
#print axioms TokenAuction.AdditionalChecks.single_slice_obstruction

import TokenAuction
import Lean.Replay
import Lean.Util.FoldConsts

/-! Verify the declarations in the proof package by walking their kernel
dependencies and replaying them in an empty kernel environment. -/

open Lean Elab Command

private def dependencies (info : ConstantInfo) : NameSet := Id.run do
  let refs := info.getUsedConstantsAsSet
  match info with
  | .inductInfo ind => return refs ++ .ofList ind.all
  | .ctorInfo ctor => return refs.insert ctor.induct
  | .recInfo recursor =>
    let mut allRefs := refs
    for rule in recursor.rules do
      allRefs := (allRefs.insert rule.ctor) ++ rule.rhs.getUsedConstantsAsSet
    return allRefs
  | .quotInfo _ => return refs.insert `Eq
  | _ => return refs

run_cmd do
  let env ← getEnv
  let modules := #[`TokenAuction.Model, `TokenAuction.Counterexample, `TokenAuction.Criterion,
    `TokenAuction.Theorem, `TokenAuction.Paper, `TokenAuction.AdditionalChecks, `TokenAuction]
  let actual := env.header.moduleNames.filter (`TokenAuction).isPrefixOf
  unless actual.size == modules.size && modules.all actual.contains do
    throwError "Unexpected proof modules {actual}"
  let mut roots : Array Name := #[]
  for mod in modules do
    let some i := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[i.toNat]!.constNames
    unless mod == `TokenAuction || !names.isEmpty do throwError "Empty proof module {mod}"
    let mut theorems : Nat := 0
    for name in names do
      let some info := env.checked.get.find? name | throwError "Missing declaration {name}"
      if info.isTheorem then theorems := theorems + 1
      if info.isUnsafe || info.isPartial then throwError "Unsafe or partial project declaration {name}"
      match info with
      | .axiomInfo _ | .opaqueInfo _ => throwError "Project axiom or opaque declaration {name}"
      | _ => pure ()
    roots := roots ++ names
    logInfo m!"{mod}: {names.size} kernel declarations, {theorems} theorems"
  for required in [``TokenAuction.Paper.real_bid_claim_fails, ``TokenAuction.Paper.rate_criterion,
      ``TokenAuction.Paper.rate_criterion_extended, ``TokenAuction.AdditionalChecks.single_slice_obstruction,
      ``TokenAuction.AdditionalChecks.boundary_fibers, ``TokenAuction.AdditionalChecks.capped_outcome_and_prices,
      ``TokenAuction.AdditionalChecks.smooth_open_extension, ``TokenAuction.AdditionalChecks.displayed_bids,
      ``TokenAuction.AdditionalChecks.arbitrary_endpoint_rate, ``TokenAuction.AdditionalChecks.subtype_rate_criterion,
      ``TokenAuction.AdditionalChecks.example_rates] do
    unless roots.contains required do throwError "Missing audit root {required}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : NameSet := {}
  let mut work := roots
  let mut reachable : Std.HashMap Name ConstantInfo := {}
  while !work.isEmpty do
    let name := work.back!
    work := work.pop
    if reachable.contains name then continue
    let some info := env.checked.get.find? name | throwError "Missing reachable declaration {name}"
    if info.isUnsafe || info.isPartial then throwError "Unsafe or partial dependency {name}"
    if let .axiomInfo _ := info then
      unless allowed.contains name do throwError "Unexpected axiom {name}"
      found := found.insert name
    reachable := reachable.insert name info
    for ref in dependencies info do
      unless reachable.contains ref do work := work.push ref
  logInfo m!"Direct dependency walk: {roots.size} local declarations, {reachable.size} reachable declarations"
  logInfo m!"Axioms reached: {found.toList}"
  let clean ← mkEmptyEnvironment
  let checked ← clean.toKernelEnv.replay reachable
  for root in roots do
    let some verified := checked.find? root | throwError "Fresh kernel did not produce {root}"
    unless verified.type == reachable[root]!.type do throwError "Type changed for {root}"
  logInfo m!"Fresh-kernel replay verified the types of all {roots.size} roots."

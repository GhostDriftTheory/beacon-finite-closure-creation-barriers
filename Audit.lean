import CreationBarriers
import Lean.Util.CollectAxioms

/-!
Fail-closed audit of kernel declarations originating in the five proof modules,
including private declarations and proof auxiliaries. Compiler-generated unsafe
runtime stages cannot be referenced by safe Lean proofs and are counted separately;
the source verifier rejects user-written unsafe code. The explicit list
below additionally prevents an accidentally unimported or renamed headline
result from silently disappearing. This audits trust dependencies, not empirical
adequacy of a model or novelty of a theorem.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : List Name := [
    `CreationBarriers.Repair, `CreationBarriers.Category,
    `CreationBarriers.Paths, `CreationBarriers.Discovery, `CreationBarriers.Bridge]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let required : List Name := [
    `CreationBarriers.Categorical.compatibleAssignments_equiv_limit,
    `CreationBarriers.Categorical.refinement_preserves_compatibility,
    `CreationBarriers.Categorical.repairFiber_equiv_pullback,
    `CreationBarriers.Categorical.extendable_iff_pullback_nonempty,
    `CreationBarriers.Categorical.permitted_pullback_iff_hits,
    `CreationBarriers.Categorical.commonCore_equiv_limit,
    `CreationBarriers.Categorical.commonCore_iff_intersection,
    `CreationBarriers.Gluing.localSurjectivity_not_globalConsistency,
    `CreationBarriers.Gluing.proper_subfamilies_feasible_cycle,
    `CreationBarriers.Gluing.acyclic_gluing_with_surjective_extensions,
    `CreationBarriers.repair_iff_hits_minimal_obstructions,
    `CreationBarriers.budgetRepair_iff_weightedHittingSet,
    `CreationBarriers.disjointObstructions_cost_lowerBound,
    `CreationBarriers.impossible_iff_empty_minBlocked,
    `CreationBarriers.overlappingObstructions_do_not_add,
    `CreationBarriers.Discovery.uniformRepair_iff_cellwise_commonDesign,
    `CreationBarriers.Discovery.refinement_preserves_budgetRepair,
    `CreationBarriers.Discovery.cell_budgetRepair_iff_weightedHittingSet,
    `CreationBarriers.Discovery.known_minimum_one,
    `CreationBarriers.Discovery.robust_minimum_n,
    `CreationBarriers.Discovery.minimal_obstructions_singletons,
    `CreationBarriers.Discovery.connected_equalities_force_rework,
    `CreationBarriers.Discovery.integrated_gap_family,
    `CreationBarriers.restrictedReachability_mono,
    `CreationBarriers.unreachable_iff_closedCut,
    `CreationBarriers.checkUnreachable_correct,
    `CreationBarriers.PathExamples.endpointFeasible_not_pathFeasible,
    `CreationBarriers.PathExamples.approval_acquisition_restores_path,
    `CreationBarriers.Economics.privateStop_socialContinue_possible,
    `CreationBarriers.reachableRepair_requires_permitted_hittingSet,
    `CreationBarriers.directRepair_complete_iff,
    `CreationBarriers.PublicBridge.good_iff_keyed_certificate,
    `CreationBarriers.PublicBridge.old_design_supports_current_row_queries,
    `CreationBarriers.PublicBridge.repaired_target_is_raw,
    `CreationBarriers.PublicBridge.repaired_verdict_matches_raw,
    `CreationBarriers.PublicBridge.keyed_coordinate_minimal,
    `CreationBarriers.PublicBridge.public_hittingSet_iff]
  let mut declarations := 0
  let mut theorems := 0
  let mut runtimeStages := 0
  let mut visitedModules : List Name := []
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.header.moduleNames[idx]!
      if modules.contains moduleName then
        declarations := declarations + 1
        if !visitedModules.contains moduleName then
          visitedModules := moduleName :: visitedModules
        if info.isUnsafe then
          runtimeStages := runtimeStages + 1
          continue
        match info with
        | .axiomInfo _ => throwError "New axiom in proof module: {name}"
        | .thmInfo _ => theorems := theorems + 1
        | _ => pure ()
        let axioms ← collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Unapproved transitive axiom {ax} in {name}"
  for moduleName in modules do
    unless visitedModules.contains moduleName do
      throwError "Missing proof module in audit: {moduleName}"
  for name in required do
    let some info := env.find? name | throwError "Missing mandatory result: {name}"
    if info.isUnsafe then throwError "Unsafe mandatory result: {name}"
    let some idx := env.getModuleIdxFor? name | throwError "Missing module origin: {name}"
    unless modules.contains env.header.moduleNames[idx]! do
      throwError "Mandatory result outside the audited proof modules: {name}"
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unapproved mandatory-result axiom {ax} in {name}"
    logInfo m!"CHECKED {name}\n  TYPE {info.type}\n  AXIOMS {axioms}"
  logInfo m!"AUDIT PASS: {declarations - runtimeStages} safe kernel declarations, including {theorems} theorem declarations; {runtimeStages} compiler runtime stages excluded, in {modules.length} modules; {required.length} required result names present. Counts include auxiliary declarations and are not counts of research contributions. Allowed axioms: {allowed}."

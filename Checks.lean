import PCP4Undecidable

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let core : List Name := [``PCP4.tilePair_injective, ``PCP4.grouping_of_equality,
    ``PCP4.match_iff_rawGroups, ``PCP4.first_head_c,
    ``PCP4.continuation_to_reaches, ``PCP4.reaches_to_continuation,
    ``PCP4.binaryTiles_length, ``PCP4.binaryTiles_distinct,
    ``PCP4.binaryTiles_nonempty, ``PCP4.ordinary_binary_four_pairs_iff_guarded_tag,
    ``PCP4.compile_exact, ``PCP4.compile_start, ``PCP4.compile_guard,
    ``PCP4.compiled_reaches_iff_cyclic, ``PCP4.compiled_pcp_iff_cyclic]
  -- BEGIN FULL AUDIT
  let full : List Name := [``PCP4.fixed_source_primrec, ``PCP4.fromFixedSource_correct,
    ``PCP4.source_halts_iff_four_pairs, ``PCP4.halting_reduces_to_four_pairs,
    ``PCP4.solvable_not_computable, ``PCP4.no_computable_promise_solver,
    ``PCP4.ordinary_four_solvable_not_computable,
    ``PCP4.indexed_ordinary_four_solvable_not_computable]
  -- END FULL AUDIT
  let env ← getEnv
  for decl in core ++ full do
    unless env.contains decl do
      throwError "Required theorem is missing: {decl}"
    let used ← collectAxioms decl
    let unexpected := used.filter (fun x => !(allowed.contains x))
    if !unexpected.isEmpty then
      throwError "{decl} has unexpected axiom dependencies: {unexpected.toList}"
    logInfo m!"Checked {decl}: {used.toList}"

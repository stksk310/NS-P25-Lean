import NSShort

/-! Print both the statements and the axioms they use. Check the actual
proof paths of the main results, including both branches of the finite test. -/

#check @NSShort.ns_sharp_short
#check @NSShort.positive_bound
#check @NSShort.p2_strong_short
#check @NSShort.p3_strong_short
#check @NSShort.defect_two_bound
#check @NSShort.equality_pattern
#check @NSShort.finite_test
#check @NSShort.finite_test_exists
#check @NSShort.staircase_tags
#check @NSShort.gap_identity
#check @NSShort.mono_gap
#check @NSShort.mono_equality_iff
#check @NSShort.Tie.generator_count
#check @NSShort.Tie.socle_count
#check @NSShort.Tie.gap_identity
#check @NSShort.Tie.equality_iff
#check @NSShort.Tie.top_ideal
#check @NSShort.Tie.extra_iff
#check @NSShort.Tie.top_slice
#check @NSShort.Tie.top_extra
#check @NSShort.Tie.extra_eq_corners
#check @NSShort.Tie.rectangular
#check @NSShort.Tie.slice_rectangle
#check @NSShort.Tie.one_corner
#check @NSShort.Tie.wrapped_gap
#check @NSShort.betti_candidates
#check @NSShort.Tie.mixed_opposite
#check @NSShort.Tie.mixed_cancel
#check @NSShort.Tie.height_bounds
#check @NSShort.Tie.top_rectangle
#check @NSShort.Tie.shifted_rectangle
#check @NSShort.Tie.two_rectangles
#check @NSShort.Tie.unique_corner
#check @NSShort.Tie.corner_set
#check @NSShort.Tie.corner_count
#check @NSShort.Tie.gap_by_height
#check @NSShort.Tie.equality_by_height
#check @NSShort.Tie.no_loss
#check @NSShort.one_wrap_swap
#check @NSShort.TestCycle.orient
#check @NSShort.CycleFrame.tie_of_weight
#check @NSShort.CycleFrame.orientation
#check @NSShort.CycleFrame.gap
#check @NSShort.CycleFrame.height_iff_equality
#check @NSShort.cycle_test_iff_height
#check @NSShort.finite_height_test

#print axioms NSShort.ns_sharp_short
#print axioms NSShort.positive_bound
#print axioms NSShort.p2_strong_short
#print axioms NSShort.p3_strong_short
#print axioms NSShort.defect_two_bound
#print axioms NSShort.equality_pattern
#print axioms NSShort.finite_test
#print axioms NSShort.finite_test_exists
#print axioms NSShort.staircase_tags
#print axioms NSShort.gap_identity
#print axioms NSShort.mono_gap
#print axioms NSShort.mono_equality_iff
#print axioms NSShort.Tie.generator_count
#print axioms NSShort.Tie.socle_count
#print axioms NSShort.Tie.gap_identity
#print axioms NSShort.Tie.equality_iff
#print axioms NSShort.Tie.top_ideal
#print axioms NSShort.Tie.extra_iff
#print axioms NSShort.Tie.top_slice
#print axioms NSShort.Tie.top_extra
#print axioms NSShort.Tie.extra_eq_corners
#print axioms NSShort.Tie.rectangular
#print axioms NSShort.Tie.slice_rectangle
#print axioms NSShort.Tie.one_corner
#print axioms NSShort.Tie.wrapped_gap
#print axioms NSShort.betti_candidates
#print axioms NSShort.Tie.mixed_opposite
#print axioms NSShort.Tie.mixed_cancel
#print axioms NSShort.Tie.height_bounds
#print axioms NSShort.Tie.top_rectangle
#print axioms NSShort.Tie.shifted_rectangle
#print axioms NSShort.Tie.two_rectangles
#print axioms NSShort.Tie.unique_corner
#print axioms NSShort.Tie.corner_set
#print axioms NSShort.Tie.corner_count
#print axioms NSShort.Tie.gap_by_height
#print axioms NSShort.Tie.equality_by_height
#print axioms NSShort.Tie.no_loss
#print axioms NSShort.one_wrap_swap
#print axioms NSShort.TestCycle.orient
#print axioms NSShort.CycleFrame.tie_of_weight
#print axioms NSShort.CycleFrame.orientation
#print axioms NSShort.CycleFrame.gap
#print axioms NSShort.CycleFrame.height_iff_equality
#print axioms NSShort.cycle_test_iff_height
#print axioms NSShort.finite_height_test

open Lean in
run_cmd
  let env ← getEnv
  for root in [``NSShort.ns_sharp_short, ``NSShort.positive_bound,
      ``NSShort.equality_pattern, ``NSShort.finite_test, ``NSShort.finite_test_exists,
      ``NSShort.finite_height_test, ``NSShort.cycle_test_iff_height] do
    let mut seen : NameSet := {}
    let mut todo : List Name := [root]
    while !todo.isEmpty do
      match todo with
      | [] => pure ()
      | n :: rest =>
        todo := rest
        if seen.contains n then continue
        seen := seen.insert n
        unless (`NSShort).isPrefixOf n do continue
        if let some c := env.find? n then
          todo := c.getUsedConstantsAsSet.toList ++ todo
    let mut required := [``NSShort.gap_identity, ``NSShort.staircase_tags,
      ``NSShort.Tie.gap_identity, ``NSShort.Tie.generator_count, ``NSShort.Tie.top_ideal,
      ``NSShort.Tie.mixed_opposite, ``NSShort.Tie.mixed_cancel, ``NSShort.Tie.top_rectangle,
      ``NSShort.Tie.shifted_rectangle, ``NSShort.Tie.two_rectangles,
      ``NSShort.Tie.unique_corner, ``NSShort.Tie.extra_iff,
      ``NSShort.Tie.corner_set, ``NSShort.Tie.corner_count, ``NSShort.Tie.gap_by_height]
    if root != ``NSShort.cycle_test_iff_height then
      required := ``NSShort.Tie.no_loss :: ``NSShort.Tie.wrapped_gap :: required
      if root != ``NSShort.positive_bound then required := ``NSShort.mono_gap :: required
    if root == ``NSShort.finite_test || root == ``NSShort.finite_height_test then
      required := ``NSShort.Tie.equality_iff :: ``NSShort.mono_equality_iff :: required
    if root == ``NSShort.cycle_test_iff_height || root == ``NSShort.finite_height_test then
      required := [``NSShort.CycleFrame.gap, ``NSShort.CycleFrame.orientation,
        ``NSShort.CycleFrame.tie_of_weight, ``NSShort.TestCycle.orient,
        ``NSShort.one_wrap_swap, ``NSShort.CycleFrame.height_iff_equality] ++ required
    if root == ``NSShort.finite_height_test then
      required := ``NSShort.cycle_test_iff_height :: required
    for n in required do
      unless seen.contains n do throwError "No proof path from {root} to {n}"
    logInfo m!"Proof dependencies verified for {root}: {required}"

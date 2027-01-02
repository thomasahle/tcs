import DetANN
import Lean.Util.CollectAxioms

/-!
Check every declaration of every local module, including private auxiliaries,
against the three ordinary axioms. Sharing the visited set keeps this linear
in the size of the dependency closure.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  let mut modules := 0
  for name in env.header.moduleNames, mod in env.header.moduleData do
    if (`DetANN).isPrefixOf name then
      modules := modules + 1
      count := count + mod.constNames.size
      state := (((mod.constNames.forM CollectAxioms.collect).run env).run state).2
  if count == 0 then throwError "No DetANN declarations were checked"
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {count} declarations in {modules} modules. Axioms {state.axioms}"

#print axioms DetANN.projection_family
#print axioms DetANN.cap_table
#print axioms DetANN.Scale.sphere_level
#print axioms DetANN.radius_children
#print axioms DetANN.Scale.size_split
#print axioms DetANN.Scale.sphere_tree
#print axioms DetANN.Scale.hamming_index
#print axioms DetANN.Scale.HammingIndex.promised
#print axioms DetANN.Sizes.admissible
#print axioms DetANN.Sizes.scaled_cost
#print axioms DetANN.Sizes.hamming_alrw
#print axioms DetANN.Sizes.Certified.promised
#print axioms DetANN.Scale.compileGate_accept
#print axioms DetANN.Scale.Tree.pack_answer
#print axioms DetANN.Sizes.packed_alrw
#print axioms DetANN.Sizes.Indexed.promised
#print axioms DetANN.projection_average
#print axioms DetANN.Sizes.quadrature_cost
#print axioms DetANN.drawScore_cast
#print axioms DetANN.Rational.level
#print axioms DetANN.Rational.preprocess_spec
#print axioms DetANN.Rational.guarded
#print axioms DetANN.Rational.eventual_ready
#print axioms DetANN.Rational.algorithm_alrw
#print axioms DetANN.Rational.index_alrw
#print axioms DetANN.Rational.index_promised
#print axioms DetANN.Blocks.simultaneous
#print axioms DetANN.Blocks.play_bound
#print axioms DetANN.Blocks.make_valid
#print axioms DetANN.Blocks.angular_margin
#print axioms DetANN.Parity.makeLabels_spec
#print axioms DetANN.Parity.Protected.promised
#print axioms DetANN.Large.index_promised
#print axioms DetANN.Large.index_alrw
#print axioms DetANN.Large.assemble_exact
#print axioms DetANN.Bundle.index_promised
#print axioms DetANN.Bundle.algorithm_alrw
#print axioms DetANN.Bundle.index_alrw
#print axioms DetANN.Bundle.subpolynomial
#print axioms DetANN.alrw
#print axioms DetANN.Bundle.near_linear_index
#print axioms DetANN.Bundle.balanced_index
#print axioms DetANN.Bundle.subpoly_query_index
#print axioms DetANN.Ahle.gap
#print axioms DetANN.Ahle.strict
#print axioms DetANN.Ahle.at_half
#print axioms DetANN.Ahle.limit
#print axioms DetANN.Ahle.figure_six
#print axioms DetANN.Seeds.boolean

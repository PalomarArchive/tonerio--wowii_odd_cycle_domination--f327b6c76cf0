module

import all Solution
meta import Lean

/-! Audit the compared statements and every declaration in their project modules. -/

#print axioms WrittenOnTheWallII.GraphConjecture392e.conjecture392e.variants.bipartite
#print axioms WrittenOnTheWallII.GraphConjecture392e.conjecture392e.variants.tree
#print axioms WrittenOnTheWallII.GraphConjecture392e.conjecture392e.variants.unicyclic
#print axioms WrittenOnTheWallII.GraphConjecture392e.conjecture392e.variants.cactus

#print axioms WrittenOnTheWallII.GraphConjecture392e.conjecture392e.variants.odd_cycles_edge_disjoint
#print axioms SimpleGraph.OddCyclesEdgeDisjoint.two_domination_degree_two_bound
#print axioms SimpleGraph.OddCyclesEdgeDisjoint.two_domination_prepaid
#print axioms SimpleGraph.OddCyclesEdgeDisjoint.two_domination_delete_min
#print axioms WrittenOnTheWallII.GraphConjecture395a.conjecture395a.variants.odd_cycles_edge_disjoint

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let isProjectModule (m : Name) : Bool := m == `Solution
  for m in env.header.moduleNames do
    if isProjectModule m && !env.header.imports.any (fun i => i.module == m && i.importAll) then
      throwError "scripts/Audit.lean must `import all {m}`"
  let mut audited : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless isProjectModule m do continue
    for c in data.constNames do
      let used ← collectAxioms c
      let extra := used.filter fun ax => !permitted.contains ax
      unless extra.isEmpty do
        throwError "{c} (module {m}) depends on {extra} outside {permitted}"
      audited := audited + 1
  if audited == 0 then
    throwError "no project declarations were found to audit"
  logInfo m!"Checked {audited} declarations against {permitted}"

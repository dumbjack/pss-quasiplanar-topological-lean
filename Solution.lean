module

public import PSS.Topology.UnconditionalTheorem11

public section

namespace PSS.Topology

/-- The explicit quadratic upper bound, with edges counted by Mathlib. -/
theorem quasiplanar_edge_bound
    {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : Drawing G) {k : ℕ} (hQ : D.IsKQuasiplanar k) :
    G.edgeFinset.card ≤ 108 * k ^ 2 * Fintype.card V :=
  topological_quasiplanar_108_k2_n_edgeFinset D hQ

end PSS.Topology

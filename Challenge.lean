module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.MetricSpace.Basic

/-!
# The quadratic edge bound for topological quasiplanar graphs

A finite simple graph drawn with simple arcs in the plane has at most
`108 * k^2 * n` undirected edges if the drawing has no family of `k` pairwise
crossing edges, where `k ≥ 2` and `n` is the number of vertices. This is the
topological upper bound of Milojević et al., arXiv:2611.21416v4, Theorem 1.1,
with an explicit constant.

An interior contact counts as a crossing, including a tangency, as in the
paper's non-endpoint intersection convention in §2.1. Adjacent edges can
cross in their interiors. The statement imposes no straight-line,
general-position or finite-intersection hypothesis on the input drawing.
-/

@[expose] public section

namespace PSS.Topology

/-- A point of the Euclidean plane. -/
abbrev Point := ℝ × ℝ

/-- A parameter strictly between the two endpoints of the represented arc. -/
def IsInteriorParam (t : ℝ) : Prop := 0 < t ∧ t < 1

/-- A simple arc parametrized by the unit interval. The map is represented by
a continuous extension to the real line. Any continuous arc on the unit
interval admits such an extension by clamping the parameter. -/
structure Arc where
  toFun : ℝ → Point
  continuous_toFun : Continuous toFun
  injective_on_unit : Set.InjOn toFun (Set.Icc (0 : ℝ) 1)

namespace Arc

/-- The endpoint corresponding to parameter zero. -/
def start (a : Arc) : Point := a.toFun 0

/-- The endpoint corresponding to parameter one. -/
def finish (a : Arc) : Point := a.toFun 1

end Arc

/-- Two arcs share a point reached at interior parameters on both arcs. -/
def InteriorMeet (a b : Arc) : Prop :=
  ∃ s t : ℝ, IsInteriorParam s ∧ IsInteriorParam t ∧ a.toFun s = b.toFun t

/-- Each undirected edge is represented once, by its endpoints in increasing order. -/
def Edge {V : Type*} [LinearOrder V] (G : SimpleGraph V) :=
  {p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2}

namespace Edge

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}

/-- The smaller endpoint in the chosen vertex order. -/
def source (e : Edge G) : V := e.1.1

/-- The larger endpoint in the chosen vertex order. -/
def target (e : Edge G) : V := e.1.2

end Edge

/-- Distinct vertices occupy distinct points. Each edge joins its prescribed
endpoints by a simple arc whose interior avoids all unrelated vertices. -/
structure Drawing {V : Type*} [LinearOrder V] (G : SimpleGraph V) where
  vertexPoint : V → Point
  vertexPoint_injective : Function.Injective vertexPoint
  curve : Edge G → Arc
  curve_start : ∀ e, (curve e).start = vertexPoint e.source
  curve_finish : ∀ e, (curve e).finish = vertexPoint e.target
  no_unrelated_vertex : ∀ e v, v ≠ e.source → v ≠ e.target →
    ∀ t, IsInteriorParam t → (curve e).toFun t ≠ vertexPoint v

namespace Drawing

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V} (D : Drawing G)

/-- Two distinct edges cross when their arcs meet in their interiors. -/
def Crosses (e f : Edge G) : Prop :=
  e ≠ f ∧ InteriorMeet (D.curve e) (D.curve f)

/-- A crossing family consists of `k` distinct edges, each pair crossing. -/
def HasCrossingFamily (k : ℕ) : Prop :=
  ∃ f : Fin k → Edge G,
    Function.Injective f ∧
    ∀ i j, i ≠ j → D.Crosses (f i) (f j)

/-- A drawing is `k`-quasiplanar when `k ≥ 2` and no such family exists. -/
def IsKQuasiplanar (k : ℕ) : Prop :=
  2 ≤ k ∧ ¬ D.HasCrossingFamily k

end Drawing

/-- The explicit quadratic upper bound on the number of undirected edges.
The vertex order selects a parametrization direction for each edge and
decidable adjacency lets Mathlib form the edge finset. -/
theorem quasiplanar_edge_bound
    {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : Drawing G) {k : ℕ} (hQ : D.IsKQuasiplanar k) :
    G.edgeFinset.card ≤ 108 * k ^ 2 * Fintype.card V := by
  sorry

end PSS.Topology

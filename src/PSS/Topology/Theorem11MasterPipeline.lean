module

public import PSS.Topology.UnconditionalBridgeAdapter
public import PSS.Topology.ConcreteTrajectoryStep
public import PSS.Topology.ActualPassagePairBundle
public import PSS.Topology.ConcreteEventTraceAssembly
public import PSS.Topology.MeshEulerInstantiation

@[expose] public section

/-!
# PSS.Topology.Theorem11MasterPipeline

Unified master pipeline for Theorem 1.1 (`edgeCount G ≤ 180 * k ^ 2 * Fintype.card V`)
over all four triangulated instantiation interfaces:

* `TopologicalDrawingInstantiation D k` (general)
* `OuterTriangleDrawingInstantiation D k` (outer boundary length `b = 3`)
* `ClosedTriangulationDrawingInstantiation D k` (closed triangulation)
* `SubdividedDrawingInstantiation D k` (arbitrary outer boundary length `b ≥ 3`)

Also packages monotonicity in `k`, the concrete small-`k` corollaries (`k = 2, 3, 4, 5`),
and the Prop-level reduction `OpenGeometricObligations D k` capturing the exact remaining
unconditional geometric existence requirement.
-/

noncomputable section

namespace PSS.Topology

section SubdividedAdapter

variable {V : Type*} [LinearOrder V] [Fintype V]
variable {G : SimpleGraph V}

/-- Drawing instantiation backed by a `SubdividedTriangulation` with arbitrary outer
face boundary length `bd_card ≥ 3`. Both mesh resource bounds (`card_M_le`, `card_T_le`)
are derived automatically from `SubdividedTriangulation.budget_of_boundary_ge_three`. -/
structure SubdividedDrawingInstantiation (D : Drawing G) (k : ℕ) where
  k_ge_two : 2 ≤ k
  quasiplanar : D.IsKQuasiplanar k
  M : Type*
  T : Type*
  E : (M × Fin 2) → Type*
  fintypeM : Fintype M
  fintypeT : Fintype T
  decEqM : DecidableEq M
  decEqT : DecidableEq T
  fintypeE : ∀ r, Fintype (E r)
  tri : SubdividedTriangulation V T M
  hbd : 3 ≤ tri.bd_card
  faceBundle : OrientedFacePairBundle D (M × Fin 2) T E
  traceData : ∀ e : Edge G, faceBundle.toPairResources.EventTraceData e

attribute [instance]
  SubdividedDrawingInstantiation.fintypeM
  SubdividedDrawingInstantiation.fintypeT
  SubdividedDrawingInstantiation.decEqM
  SubdividedDrawingInstantiation.decEqT
  SubdividedDrawingInstantiation.fintypeE

namespace SubdividedDrawingInstantiation

/-- Automatically derived `MeshResourceBudget` for any `b ≥ 3`. -/
theorem budget {D : Drawing G} {k : ℕ} (s : SubdividedDrawingInstantiation D k) :
    MeshResourceBudget (Fintype.card s.M) (Fintype.card s.T) (Fintype.card V) :=
  s.tri.budget_of_boundary_ge_three s.hbd

/-- Edge-count bound derived automatically from the Euler mesh budget. -/
theorem card_M_le {D : Drawing G} {k : ℕ} (s : SubdividedDrawingInstantiation D k) :
    Fintype.card s.M ≤ 9 * Fintype.card V + 3 :=
  s.budget.edges_le

/-- Face-count bound derived automatically from the Euler mesh budget. -/
theorem card_T_le {D : Drawing G} {k : ℕ} (s : SubdividedDrawingInstantiation D k) :
    Fintype.card s.T ≤ 5 * Fintype.card V + 1 :=
  s.budget.faces_le

/-- Oriented-side charging bound derived from the subdivided Euler mesh budget. -/
theorem oriented_side_charging {D : Drawing G} {k : ℕ}
    (s : SubdividedDrawingInstantiation D k) (hV : 1 ≤ Fintype.card V) :
    (k - 1) * (2 * Fintype.card s.M) + 6 * k ^ 2 * Fintype.card s.T ≤
        60 * k ^ 2 * Fintype.card V ∧
      3 * ((k - 1) * (2 * Fintype.card s.M) + 6 * k ^ 2 * Fintype.card s.T) ≤
        180 * k ^ 2 * Fintype.card V :=
  oriented_side_charging_of_budget s.budget hV (by have := s.k_ge_two; omega)

/-- Convert a `SubdividedDrawingInstantiation` (with arbitrary `b ≥ 3`) into the
canonical `TopologicalDrawingInstantiation D k`. -/
def toInstantiation {D : Drawing G} {k : ℕ}
    (s : SubdividedDrawingInstantiation D k) :
    TopologicalDrawingInstantiation D k where
  k_ge_two := s.k_ge_two
  quasiplanar := s.quasiplanar
  M := s.M
  T := s.T
  E := s.E
  fintypeM := s.fintypeM
  fintypeT := s.fintypeT
  fintypeE := s.fintypeE
  faceBundle := s.faceBundle
  traceData := s.traceData
  card_M_le := s.card_M_le
  card_T_le := s.card_T_le

end SubdividedDrawingInstantiation

/-- Theorem 1.1 specialized to any `SubdividedDrawingInstantiation D k` with `b ≥ 3`. -/
theorem topological_quasiplanar_180_k2_n_of_subdivided
    {D : Drawing G} {k : ℕ}
    (s : SubdividedDrawingInstantiation D k)
    (hsimple : edgeCount G ≤ Fintype.card V * Fintype.card V) :
    edgeCount G ≤ 180 * k ^ 2 * Fintype.card V :=
  topological_quasiplanar_180_k2_n_of_instantiation s.toInstantiation hsimple

end SubdividedAdapter

section MasterPipeline

variable {V : Type*} [LinearOrder V] [Fintype V]
variable {G : SimpleGraph V}

/-- Unified wrapper covering all four triangulated instantiation interfaces
for a drawing `D : Drawing G` and parameter `k`. -/
inductive AnyTriangulatedInstantiation.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    (D : Drawing G) (k : ℕ) : Type (max (u + 1) (v + 1) (w + 1) (z + 1)) where
  | general : TopologicalDrawingInstantiation.{u, v, w, z} D k → AnyTriangulatedInstantiation D k
  | outerTriangle : OuterTriangleDrawingInstantiation.{u, v, w, z} D k → AnyTriangulatedInstantiation D k
  | closed : ClosedTriangulationDrawingInstantiation.{u, v, w, z} D k → AnyTriangulatedInstantiation D k
  | subdivided : SubdividedDrawingInstantiation.{u, v, w, z} D k → AnyTriangulatedInstantiation D k

/-- Master Theorem 1.1 pipeline: any of the four triangulated instantiations yields
the quasiplanar edge bound `edgeCount G ≤ 180 * k ^ 2 * Fintype.card V`. -/
theorem theorem11_master_pipeline
    {D : Drawing G} {k : ℕ}
    (inst : AnyTriangulatedInstantiation D k)
    (hsimple : edgeCount G ≤ Fintype.card V * Fintype.card V) :
    edgeCount G ≤ 180 * k ^ 2 * Fintype.card V := by
  cases inst with
  | general g =>
      exact topological_quasiplanar_180_k2_n_of_instantiation g hsimple
  | outerTriangle o =>
      exact topological_quasiplanar_180_k2_n_of_outer_triangle o
  | closed c =>
      exact topological_quasiplanar_180_k2_n_of_closed_triangulation c
  | subdivided s =>
      exact topological_quasiplanar_180_k2_n_of_subdivided s hsimple

/-- Monotonicity wrapper for `theorem11_master_pipeline`: the bound holds for any `k' ≥ k`. -/
theorem theorem11_master_pipeline_mono
    {D : Drawing G} {k k' : ℕ}
    (inst : AnyTriangulatedInstantiation D k)
    (hk : k ≤ k')
    (hsimple : edgeCount G ≤ Fintype.card V * Fintype.card V) :
    edgeCount G ≤ 180 * k' ^ 2 * Fintype.card V :=
  edgeCount_le_180_k2_n_mono hk (theorem11_master_pipeline inst hsimple)

/-- Bundled concrete bounds from `theorem11_master_pipeline` for `k = 2, 3, 4, 5`:
`720n`, `1620n`, `2880n`, and `4500n`. -/
theorem theorem11_small_k_summary
    {D : Drawing G}
    (hsimple : edgeCount G ≤ Fintype.card V * Fintype.card V) :
    (AnyTriangulatedInstantiation D 2 → edgeCount G ≤ 720 * Fintype.card V) ∧
    (AnyTriangulatedInstantiation D 3 → edgeCount G ≤ 1620 * Fintype.card V) ∧
    (AnyTriangulatedInstantiation D 4 → edgeCount G ≤ 2880 * Fintype.card V) ∧
    (AnyTriangulatedInstantiation D 5 → edgeCount G ≤ 4500 * Fintype.card V) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro inst
    simpa only [show 180 * 2 ^ 2 = 720 by decide] using theorem11_master_pipeline inst hsimple
  · intro inst
    simpa only [show 180 * 3 ^ 2 = 1620 by decide] using theorem11_master_pipeline inst hsimple
  · intro inst
    simpa only [show 180 * 4 ^ 2 = 2880 by decide] using theorem11_master_pipeline inst hsimple
  · intro inst
    simpa only [show 180 * 5 ^ 2 = 4500 by decide] using theorem11_master_pipeline inst hsimple

/-- Exact remaining unconditional geometric existence obligation for Theorem 1.1:
every admissible drawing `D : Drawing G` at parameter `k` admits at least one
`AnyTriangulatedInstantiation D k`. -/
def OpenGeometricObligations.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    (D : Drawing G) (k : ℕ) : Prop :=
  Nonempty (AnyTriangulatedInstantiation.{u, v, w, z} D k)

/-- Unconditional Theorem 1.1 deduced directly from `OpenGeometricObligations D k`
and simplicity of the underlying graph `G`. -/
theorem theorem11_unconditional_of_obligations.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {k : ℕ}
    (hob : OpenGeometricObligations.{u, v, w, z} D k)
    (hsimple : edgeCount G ≤ Fintype.card V * Fintype.card V) :
    edgeCount G ≤ 180 * k ^ 2 * Fintype.card V := by
  rcases hob with ⟨inst⟩
  exact theorem11_master_pipeline inst hsimple

end MasterPipeline

end PSS.Topology

module

public import PSS.Topology.Theorem11MasterPipeline
public import PSS.Topology.GenericTrajectoryGlue
public import PSS.Topology.ActualFaceSixPairBridge
public import PSS.Topology.GenericEventChainGlue
public import PSS.Topology.GenericMeshBudgetGlue

@[expose] public section

/-!
# Obligations Reduction Pipeline

Decomposes the remaining constructive geometric data needed for
`SubdividedDrawingInstantiation` into `GeometricSubObligations` (and its
propositional truncation `OpenSubObligations`), bridges directly into
`AnyTriangulatedInstantiation` / `OpenGeometricObligations`, and derives
Theorem 11 bounds, `k`-monotonicity, closed/outer-triangle reductions,
and concrete small-`k` bounds (`k = 2, 3, 4, 5`).
-/

noncomputable section

namespace PSS.Topology

/-- Constructive decomposition of the remaining geometric obligations required
to instantiate `SubdividedDrawingInstantiation`. -/
structure GeometricSubObligations.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V}
    (D : Drawing G) (k : ℕ) :
    Type (max (u + 1) (v + 1) (w + 1) (z + 1)) where
  k_ge_two : 2 ≤ k
  quasiplanar : D.IsKQuasiplanar k
  M : Type v
  T : Type w
  E : (M × Fin 2) → Type z
  fintypeM : Fintype M
  fintypeT : Fintype T
  decEqM : DecidableEq M
  decEqT : DecidableEq T
  fintypeE : ∀ r, Fintype (E r)
  tri : SubdividedTriangulation V T M
  hbd : 3 ≤ tri.bd_card
  faceBundle : OrientedFacePairBundle D (M × Fin 2) T E
  traceData : ∀ e : Edge G, faceBundle.toPairResources.EventTraceData e

/-- Propositional truncation of `GeometricSubObligations`. -/
def OpenSubObligations.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V}
    (D : Drawing G) (k : ℕ) : Prop :=
  Nonempty (GeometricSubObligations.{u, v, w, z} D k)

/-- Build a `SubdividedDrawingInstantiation` from `GeometricSubObligations`. -/
def GeometricSubObligations.toSubdividedInstantiation.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {k : ℕ}
    (h : GeometricSubObligations.{u, v, w, z} D k) :
    SubdividedDrawingInstantiation.{u, v, w, z} D k where
  k_ge_two := h.k_ge_two
  quasiplanar := h.quasiplanar
  M := h.M
  T := h.T
  E := h.E
  fintypeM := h.fintypeM
  fintypeT := h.fintypeT
  decEqM := h.decEqM
  decEqT := h.decEqT
  fintypeE := h.fintypeE
  tri := h.tri
  hbd := h.hbd
  faceBundle := h.faceBundle
  traceData := h.traceData

/-- Embed `GeometricSubObligations` into `AnyTriangulatedInstantiation`. -/
def GeometricSubObligations.toAnyInstantiation.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {k : ℕ}
    (h : GeometricSubObligations.{u, v, w, z} D k) :
    AnyTriangulatedInstantiation.{u, v, w, z} D k :=
  AnyTriangulatedInstantiation.subdivided h.toSubdividedInstantiation

/-- Derive `OpenGeometricObligations` from `GeometricSubObligations`. -/
theorem GeometricSubObligations.toOpenGeometricObligations.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {k : ℕ}
    (h : GeometricSubObligations.{u, v, w, z} D k) :
    OpenGeometricObligations.{u, v, w, z} D k :=
  ⟨h.toAnyInstantiation⟩

/-- Theorem 11 edge bound from `GeometricSubObligations`. -/
theorem theorem11_of_sub_obligations.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {k : ℕ}
    (h : GeometricSubObligations.{u, v, w, z} D k)
    (hedge : edgeCount G ≤ Fintype.card V * Fintype.card V) :
    edgeCount G ≤ 180 * k ^ 2 * Fintype.card V :=
  theorem11_unconditional_of_obligations h.toOpenGeometricObligations hedge

/-- `OpenSubObligations` implies `OpenGeometricObligations`. -/
theorem openSubObligations_implies_openGeometricObligations.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {k : ℕ}
    (h : OpenSubObligations.{u, v, w, z} D k) :
    OpenGeometricObligations.{u, v, w, z} D k :=
  h.elim GeometricSubObligations.toOpenGeometricObligations

/-- Theorem 11 edge bound from `OpenSubObligations`. -/
theorem theorem11_of_open_sub_obligations.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {k : ℕ}
    (h : OpenSubObligations.{u, v, w, z} D k)
    (hedge : edgeCount G ≤ Fintype.card V * Fintype.card V) :
    edgeCount G ≤ 180 * k ^ 2 * Fintype.card V :=
  theorem11_unconditional_of_obligations
    (openSubObligations_implies_openGeometricObligations h) hedge

/-- Monotonicity of `GeometricSubObligations` in `k`. -/
def GeometricSubObligations.mono.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {k k' : ℕ}
    (h : GeometricSubObligations.{u, v, w, z} D k)
    (hk : k ≤ k')
    (hq : D.IsKQuasiplanar k → D.IsKQuasiplanar k') :
    GeometricSubObligations.{u, v, w, z} D k' where
  k_ge_two := le_trans h.k_ge_two hk
  quasiplanar := hq h.quasiplanar
  M := h.M
  T := h.T
  E := h.E
  fintypeM := h.fintypeM
  fintypeT := h.fintypeT
  decEqM := h.decEqM
  decEqT := h.decEqT
  fintypeE := h.fintypeE
  tri := h.tri
  hbd := h.hbd
  faceBundle := h.faceBundle
  traceData := h.traceData

/-- Monotonicity of `OpenSubObligations` in `k`. -/
theorem open_sub_obligations_mono.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {k k' : ℕ}
    (hk : k ≤ k')
    (hq : D.IsKQuasiplanar k → D.IsKQuasiplanar k')
    (h : OpenSubObligations.{u, v, w, z} D k) :
    OpenSubObligations.{u, v, w, z} D k' :=
  h.elim fun s => ⟨s.mono hk hq⟩

/-- Monotone Theorem 11 bound from `GeometricSubObligations`. -/
theorem theorem11_of_sub_obligations_mono.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {k k' : ℕ}
    (hk : k ≤ k')
    (hq : D.IsKQuasiplanar k → D.IsKQuasiplanar k')
    (h : GeometricSubObligations.{u, v, w, z} D k)
    (hedge : edgeCount G ≤ Fintype.card V * Fintype.card V) :
    edgeCount G ≤ 180 * k' ^ 2 * Fintype.card V :=
  theorem11_of_sub_obligations (h.mono hk hq) hedge

/-- Obtain `OpenGeometricObligations` from a `ClosedTriangulationDrawingInstantiation`. -/
theorem open_sub_obligations_of_closed.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {k : ℕ}
    (h : ClosedTriangulationDrawingInstantiation.{u, v, w, z} D k) :
    OpenGeometricObligations.{u, v, w, z} D k :=
  ⟨AnyTriangulatedInstantiation.closed h⟩

/-- Obtain `OpenGeometricObligations` from an `OuterTriangleDrawingInstantiation`. -/
theorem open_sub_obligations_of_outer_triangle.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {k : ℕ}
    (h : OuterTriangleDrawingInstantiation.{u, v, w, z} D k) :
    OpenGeometricObligations.{u, v, w, z} D k :=
  ⟨AnyTriangulatedInstantiation.outerTriangle h⟩

/-- Concrete Theorem 11 bounds for `k = 2, 3, 4, 5` (`720n`, `1620n`, `2880n`, `4500n`)
from `OpenSubObligations`. -/
theorem theorem11_small_k_of_open_sub_obligations.{u, v, w, z}
    {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G}
    (hedge : edgeCount G ≤ Fintype.card V * Fintype.card V) :
    (OpenSubObligations.{u, v, w, z} D 2 → edgeCount G ≤ 720 * Fintype.card V) ∧
    (OpenSubObligations.{u, v, w, z} D 3 → edgeCount G ≤ 1620 * Fintype.card V) ∧
    (OpenSubObligations.{u, v, w, z} D 4 → edgeCount G ≤ 2880 * Fintype.card V) ∧
    (OpenSubObligations.{u, v, w, z} D 5 → edgeCount G ≤ 4500 * Fintype.card V) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    simpa only [show 180 * 2 ^ 2 = 720 by decide] using theorem11_of_open_sub_obligations h hedge
  · intro h
    simpa only [show 180 * 3 ^ 2 = 1620 by decide] using theorem11_of_open_sub_obligations h hedge
  · intro h
    simpa only [show 180 * 4 ^ 2 = 2880 by decide] using theorem11_of_open_sub_obligations h hedge
  · intro h
    simpa only [show 180 * 5 ^ 2 = 4500 by decide] using theorem11_of_open_sub_obligations h hedge

end PSS.Topology

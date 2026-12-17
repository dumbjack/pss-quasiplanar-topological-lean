module

public import PSS.Topology.PolygonalCutFiniteness

@[expose] public section
noncomputable section
namespace PSS.Topology

/-- Affine charts preserve the exact finite segment representation. -/
theorem triangleChart_chainTrace (A B C : Point) (hd : triangleDet A B C ≠ 0)
    (f : ℕ → Point) (n : ℕ) :
    triangleChart A B C hd '' indexedChainTrace f n =
      indexedChainTrace (fun j => triangleChart A B C hd (f j)) n := by
  ext z
  constructor
  · rintro ⟨p,⟨j,hj,hp⟩,rfl⟩
    refine ⟨j,hj,?_⟩
    rw [← triangleChart_closedSegment A B C (f j) (f (j+1)) hd]
    exact ⟨p,hp,rfl⟩
  · rintro ⟨j,hj,hz⟩
    change z ∈ closedSegment (triangleChart A B C hd (f j))
      (triangleChart A B C hd (f (j+1))) at hz
    rw [← triangleChart_closedSegment A B C (f j) (f (j+1)) hd] at hz
    obtain ⟨p,hp,rfl⟩ := hz
    exact ⟨p,⟨j,hj,hp⟩,rfl⟩

theorem Arc.mapPlane_closedTrace (a : Arc) (φ : Point ≃ₜ Point) :
    (a.mapPlane φ).closedTrace = φ '' a.closedTrace := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨a.toFun t,⟨t,ht,rfl⟩,rfl⟩
  · rintro ⟨x,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,rfl⟩

theorem Arc.triangleChart_polygonalTrace (a : Arc) (A B C : Point)
    (hd : triangleDet A B C ≠ 0) (f : ℕ → Point) (n : ℕ)
    (h : a.closedTrace = indexedChainTrace f n) :
    (a.mapPlane (triangleChart A B C hd)).closedTrace =
      indexedChainTrace (fun j => triangleChart A B C hd (f j)) n := by
  rw [Arc.mapPlane_closedTrace,h,triangleChart_chainTrace]

/-- A supporting line avoids all the finitely many segment vertices.
This is an algebraic genericity condition, independent of the third
triangle vertex or of the parametrization. -/
theorem triangleChart_height_ne_zero (A B C z : Point)
    (hd : triangleDet A B C ≠ 0) (hz : triangleDet A B z ≠ 0) :
    (triangleChart A B C hd z).2 ≠ 0 := by
  change triangleDet A B z / triangleDet A B C ≠ 0
  exact div_ne_zero hz hd

theorem Arc.finite_segment_cutHits (a : Arc) (A B C : Point)
    (hd : triangleDet A B C ≠ 0) (f : ℕ → Point) (n : ℕ)
    (htrace : a.closedTrace = indexedChainTrace f n)
    (hgeneric : ∀ j ≤ n, triangleDet A B (f j) ≠ 0) :
    (a.cutHitParams (closedSegment A B)).Finite := by
  have ht := a.triangleChart_polygonalTrace A B C hd f n htrace
  have hf := (a.mapPlane (triangleChart A B C hd)).finite_horizontal_side_hits n
    (fun j => triangleChart A B C hd (f j)) ht
    (fun j hj => triangleChart_height_ne_zero _ _ _ _ hd (hgeneric j hj.le)) 0 1
  rw [← triangleChart_base A B C hd,Arc.mapPlane_cutHitParams] at hf
  exact hf

theorem Arc.transverse_segment_of_generic (a : Arc) (A B C : Point)
    (hd : triangleDet A B C ≠ 0) (f : ℕ → Point) (n : ℕ)
    (htrace : a.closedTrace = indexedChainTrace f n)
    (hgeneric : ∀ j ≤ n, triangleDet A B (f j) ≠ 0)
    (t : ℝ) (ht : IsInteriorParam t) (hm : a.toFun t ∈ closedSegment A B) :
    (a.mapPlane (triangleChart A B C hd)).TransverseAt t := by
  have hbase : triangleChart A B C hd (a.toFun t) ∈ horizontalBase 0 1 := by
    rw [← triangleChart_base A B C hd]
    exact ⟨_,hm,rfl⟩
  exact (a.mapPlane (triangleChart A B C hd)).transverse_horizontal_of_polygonal
    n (fun j => triangleChart A B C hd (f j))
    (a.triangleChart_polygonalTrace A B C hd f n htrace)
    (fun j hj => triangleChart_height_ne_zero _ _ _ _ hd (hgeneric j hj))
    t ht hbase.2

theorem Arc.cutHits_iUnion (a : Arc) {P : Type*} (K : P → Set Point) :
    a.cutHitParams (⋃ i, K i) = ⋃ i, a.cutHitParams (K i) := by
  ext t
  constructor
  · intro ht
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht.2
    exact Set.mem_iUnion.mpr ⟨i,ht.1,hi⟩
  · intro ht
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
    exact ⟨hi.1,Set.mem_iUnion.mpr ⟨i,hi.2⟩⟩

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

/-- Generic finite polygonal cuts give all the finiteness and
transversality premises of the geometric lune normalization. The
remaining input is an actual compatible, vertex-free triangle mesh. -/
theorem Drawing.no_returns_of_generic_polygonal_mesh
    (D : Drawing G) (P : Type*) [Finite P]
    (A B C : P → Point) (hd : ∀ i, triangleDet (A i) (B i) (C i) ≠ 0)
    (S : P → Set Point) (hS : ∀ i, IsClosed (S i))
    (hK : ∀ i, (⋃ j, closedSegment (A j) (B j)) = closedSegment (A i) (B i) ∪ S i)
    (hsep : ∀ i, ∀ z ∈ closedSegment (A i) (B i), z ≠ A i → z ≠ B i → z ∉ S i)
    (hend : ∀ i e, A i ∉ (D.curve e).closedTrace ∧ B i ∉ (D.curve e).closedTrace)
    (hvside : ∀ i v, D.vertexPoint v ∉ closedSegment (A i) (B i))
    (hvT : ∀ i v, D.vertexPoint v ∉ openTriangle (A i) (B i) (C i))
    (n : Edge G → ℕ) (f : Edge G → ℕ → Point)
    (htrace : ∀ e, (D.curve e).closedTrace = indexedChainTrace (f e) (n e))
    (hgeneric : ∀ i e j, j ≤ n e → triangleDet (A i) (B i) (f e j) ≠ 0) :
    ∃ X : FiniteCutDrawing G (⋃ j, closedSegment (A j) (B j)),
      X.val.vertexPoint = D.vertexPoint ∧
      (∀ e g, X.val.Crosses e g → D.Crosses e g) ∧
      X.val.CutGermSubset D (⋃ j, closedSegment (A j) (B j)) ∧
      ∀ i, IsEmpty (SideReturn X.val (closedSegment (A i) (B i))
        (openTriangle (A i) (B i) (C i))) := by
  have hf (e : Edge G) : ((D.curve e).cutHitParams (⋃ i, closedSegment (A i) (B i))).Finite := by
    rw [Arc.cutHits_iUnion]
    exact Set.finite_iUnion (fun i => (D.curve e).finite_segment_cutHits _ _ _
      (hd i) (f e) (n e) (htrace e) (hgeneric i e))
  have htrans (i : P) :
      (D.mapPlane (triangleChart (A i) (B i) (C i) (hd i))).StrongHorizontalTransverse 0 1 := by
    intro e t ht hm
    rw [← triangleChart_base (A i) (B i) (C i) (hd i)] at hm
    obtain ⟨z,hz,he⟩ := hm
    have heq : z = (D.curve e).toFun t := (triangleChart _ _ _ (hd i)).injective he
    exact (D.curve e).transverse_segment_of_generic _ _ _ (hd i) (f e) (n e)
      (htrace e) (hgeneric i e) t ht (heq ▸ hz)
  apply no_geometric_triangle_returns D _ hf P A B C hd S hS hK hsep _ hvside hvT htrans
  intro i e t ht _
  have hm : (D.curve e).toFun t ∈ (D.curve e).closedTrace :=
    ⟨t,interiorParam_mem ht,rfl⟩
  exact ⟨fun he => (hend i e).1 (he ▸ hm),fun he => (hend i e).2 (he ▸ hm)⟩

end PSS.Topology

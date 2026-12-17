module

public import PSS.Topology.GlobalVertexRayBalls

@[expose] public section
noncomputable section
namespace PSS.Topology

def triangleBoundary (A B C : Point) : Set Point :=
  closedSegment A B ∪ closedSegment B C ∪ closedSegment C A

theorem triangleBoundary_subset_closedTriangle (A B C : Point)
    (hd : triangleDet A B C ≠ 0) :
    triangleBoundary A B C ⊆ closedTriangle A B C hd := by
  intro z hz
  have hh : z ∈ closedTriangle A B C hd \ openTriangle A B C :=
    (closedTriangle_diff_openTriangle A B C hd).symm ▸ hz
  exact hh.1

theorem triangleDet_segmentPoint (x y : Point) (t : ℝ) :
    triangleDet x y (segmentPoint x y t) = 0 := by
  unfold triangleDet segmentPoint
  simp only
  ring

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain}

theorem Drawing.point_avoiding_chain_lines_notMem_trace (D : Drawing G)
    (C : ∀ e, (D.curve e).SimpleChain) (p : Point)
    (h : ∀ x ∈ D.chainVertices C, ∀ y ∈ D.chainVertices C, x ≠ y →
      triangleDet x y p ≠ 0) (e : Edge G) :
    p ∉ (D.curve e).closedTrace := by
  intro hm
  rw [(C e).trace_eq] at hm
  obtain ⟨i,hi,t,ht,rfl⟩ := hm
  exact h _ (D.chainVertex_mem C e i hi.le) _ (D.chainVertex_mem C e (i+1) (by omega))
    ((C e).nondegenerate i hi) (triangleDet_segmentPoint _ _ _)

namespace VertexRayBalls

theorem source_boundary_unique (T : VertexRayBalls D C) (e : Edge G)
    (A B H : Point) (hd : triangleDet A B H ≠ 0)
    (hc : D.vertexPoint e.source ∈ openTriangle A B H)
    (hsub : closedTriangle A B H hd ⊆ Metric.closedBall (D.vertexPoint e.source) (T.r e.source)) :
    ∃! z, z ∈ (D.curve e).closedTrace ∧ z ∈ triangleBoundary A B H := by
  have h0 : (C e).f 0 = D.vertexPoint e.source :=
    (C e).start_eq.trans (D.curve_start e)
  have h1 : (C e).f 1 ≠ D.vertexPoint e.source := by
    rw [← h0]
    exact ((C e).nondegenerate 0 (C e).n_pos).symm
  have hout : (C e).f 1 ∉ closedTriangle A B H hd :=
    fun hm => T.chainVertex_outside e.source e 1 (C e).n_pos h1 (hsub hm)
  obtain ⟨z,hz,huniq⟩ := segment_triangle_boundary_unique A B H ((C e).f 0)
    ((C e).f 1) hd (h0.symm ▸ hc) hout
  refine ⟨z,⟨?_,hz.2⟩,?_⟩
  · rw [(C e).trace_eq]
    exact ⟨0,(C e).n_pos,hz.1⟩
  · rintro q ⟨hq,hqb⟩
    exact huniq q ⟨T.only_initial_segment e hq (hsub (triangleBoundary_subset_closedTriangle _ _ _ hd hqb)),hqb⟩

theorem target_boundary_unique (T : VertexRayBalls D C) (e : Edge G)
    (A B H : Point) (hd : triangleDet A B H ≠ 0)
    (hc : D.vertexPoint e.target ∈ openTriangle A B H)
    (hsub : closedTriangle A B H hd ⊆ Metric.closedBall (D.vertexPoint e.target) (T.r e.target)) :
    ∃! z, z ∈ (D.curve e).closedTrace ∧ z ∈ triangleBoundary A B H := by
  let j := (C e).n-1
  have hj : j+1 = (C e).n := by dsimp [j]; have h := (C e).n_pos; omega
  have hjn : j < (C e).n := by omega
  have h0 : (C e).f (C e).n = D.vertexPoint e.target :=
    (C e).finish_eq.trans (D.curve_finish e)
  have h1 : (C e).f j ≠ D.vertexPoint e.target := by
    rw [← h0,← hj]
    exact (C e).nondegenerate j hjn
  have hout : (C e).f j ∉ closedTriangle A B H hd :=
    fun hm => T.chainVertex_outside e.target e j hjn.le h1 (hsub hm)
  obtain ⟨z,hz,huniq⟩ := segment_triangle_boundary_unique A B H ((C e).f (C e).n)
    ((C e).f j) hd (h0.symm ▸ hc) hout
  have hsym : closedSegment ((C e).f (C e).n) ((C e).f j) =
      closedSegment ((C e).f j) ((C e).f (C e).n) := by
    simp only [closedSegment_eq_segment]; rw [segment_symm]
  refine ⟨z,⟨?_,hz.2⟩,?_⟩
  · rw [(C e).trace_eq]
    exact ⟨j,hjn,by rw [hj,← hsym]; exact hz.1⟩
  · rintro q ⟨hq,hqb⟩
    have hm := T.only_terminal_segment e hq (hsub (triangleBoundary_subset_closedTriangle _ _ _ hd hqb))
    exact huniq q ⟨hsym.symm ▸ hm,hqb⟩

end VertexRayBalls

/-- Geometric vertex neighborhoods constructed from a simple polygonal
drawing. All local triangle properties needed for the paper's setup,
apart from the global common genericity of connecting mesh sides. -/
structure VertexTriangleSystem (D : Drawing G) (C : ∀ e, (D.curve e).SimpleChain) where
  A : V → Point
  B : V → Point
  H : V → Point
  positive : ∀ v, 0 < triangleDet (A v) (B v) (H v)
  center_inside : ∀ v, D.vertexPoint v ∈ openTriangle (A v) (B v) (H v)
  disjoint : ∀ v w, v ≠ w →
    Disjoint (closedTriangle (A v) (B v) (H v) (positive v).ne')
      (closedTriangle (A w) (B w) (H w) (positive w).ne')
  nonincident_disjoint : ∀ v e, v ≠ e.source → v ≠ e.target →
    Disjoint (closedTriangle (A v) (B v) (H v) (positive v).ne') (D.curve e).closedTrace
  source_hit : ∀ e, ∃! z, z ∈ (D.curve e).closedTrace ∧
    z ∈ triangleBoundary (A e.source) (B e.source) (H e.source)
  target_hit : ∀ e, ∃! z, z ∈ (D.curve e).closedTrace ∧
    z ∈ triangleBoundary (A e.target) (B e.target) (H e.target)
  corners_avoid : ∀ v e, A v ∉ (D.curve e).closedTrace ∧
    B v ∉ (D.curve e).closedTrace ∧ H v ∉ (D.curve e).closedTrace
  sides_generic : ∀ v z, z ∈ D.chainVertices C →
    triangleDet (A v) (B v) z ≠ 0 ∧ triangleDet (B v) (H v) z ≠ 0 ∧
    triangleDet (H v) (A v) z ≠ 0

theorem Drawing.exists_vertexTriangleSystem (D : Drawing G)
    (C : ∀ e, (D.curve e).SimpleChain) : Nonempty (VertexTriangleSystem D C) := by
  obtain ⟨T⟩ := D.exists_vertexRayBalls C
  choose A B H hd hc hs hfA hfB hfH hgeneric hlines using fun v =>
    exists_generic_small_triangle (D.vertexPoint v) (T.r v) (T.pos v)
      (D.chainVertices C) (D.chainVertices_finite C)
  refine ⟨⟨A,B,H,hd,hc,?_,?_,?_,?_,?_,hgeneric⟩⟩
  · intro v w hne
    exact (T.disjoint v w hne).mono (hs v) (hs w)
  · intro v e hv₁ hv₂
    apply Set.disjoint_left.mpr
    intro z hz he
    exact (Set.disjoint_left.mp (T.trim v)) (hs v hz)
      (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨e,hv₁,hv₂⟩,he⟩))))
  · intro e
    exact T.source_boundary_unique e _ _ _ (hd e.source).ne' (hc e.source) (hs e.source)
  · intro e
    exact T.target_boundary_unique e _ _ _ (hd e.target).ne' (hc e.target) (hs e.target)
  · intro v e
    exact ⟨D.point_avoiding_chain_lines_notMem_trace C _ (fun x hx y hy hne => (hlines v x hx y hy hne).1) e,
      D.point_avoiding_chain_lines_notMem_trace C _ (fun x hx y hy hne => (hlines v x hx y hy hne).2.1) e,
      D.point_avoiding_chain_lines_notMem_trace C _ (fun x hx y hy hne => (hlines v x hx y hy hne).2.2) e⟩

end PSS.Topology

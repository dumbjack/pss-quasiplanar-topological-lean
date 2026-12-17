module

public import PSS.Topology.TrianglePerturbation

@[expose] public section
noncomputable section
namespace PSS.Topology

def smallCornerA (v : Point) (r : ℝ) : Point := (v.1-r/4,v.2-r/4)
def smallCornerB (v : Point) (r : ℝ) : Point := (v.1+r/4,v.2-r/4)
def smallCornerH (v : Point) (r : ℝ) : Point := (v.1,v.2+r/4)

theorem small_corner_triangle (v : Point) (r : ℝ) (hr : 0 < r) :
    0 < triangleDet (smallCornerA v r) (smallCornerB v r) (smallCornerH v r) ∧
    v ∈ openTriangle (smallCornerA v r) (smallCornerB v r) (smallCornerH v r) := by
  have hp : 0 < r*r := mul_pos hr hr
  have hd : 0 < triangleDet (smallCornerA v r) (smallCornerB v r) (smallCornerH v r) := by
    unfold triangleDet smallCornerA smallCornerB smallCornerH
    dsimp
    nlinarith
  refine ⟨hd,?_⟩
  apply mem_openTriangle_of_positive_dets _ _ _ _ hd <;>
    simp only [triangleDet,smallCornerA,smallCornerB,smallCornerH] <;> nlinarith

theorem small_corner_distances (v : Point) (r : ℝ) (hr : 0 < r) :
    dist (smallCornerA v r) v = r/4 ∧
    dist (smallCornerB v r) v = r/4 ∧ dist (smallCornerH v r) v = r/4 := by
  have hd : 0 < r/4 := by positivity
  refine ⟨?_,?_,?_⟩
  · rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    change max |v.1-r/4-v.1| |v.2-r/4-v.2| = r/4
    rw [show v.1-r/4-v.1 = -(r/4) by ring,show v.2-r/4-v.2 = -(r/4) by ring,
      abs_neg,abs_of_pos hd,max_self]
  · rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    change max |v.1+r/4-v.1| |v.2-r/4-v.2| = r/4
    rw [show v.1+r/4-v.1 = r/4 by ring,show v.2-r/4-v.2 = -(r/4) by ring,
      abs_neg,abs_of_pos hd,max_self]
  · rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    change max |v.1-v.1| |v.2+r/4-v.2| = r/4
    rw [sub_self,show v.2+r/4-v.2=r/4 by ring,abs_zero,abs_of_pos hd,max_eq_right hd.le]

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain}

def allRayBalls (T : VertexRayBalls D C) : Set Point :=
  ⋃ v, Metric.closedBall (D.vertexPoint v) (T.r v)

def allEdgeTraces (D : Drawing G) : Set Point :=
  ⋃ e, (D.curve e).closedTrace

theorem exists_ray_balls_and_traces_bound (T : VertexRayBalls D C) :
    ∃ R > 0, allRayBalls T ∪ allEdgeTraces D ⊆ Metric.closedBall (0:Point) R := by
  have h1 : Bornology.IsBounded (allRayBalls T) :=
    Bornology.isBounded_iUnion.mpr (fun _ => Metric.isBounded_closedBall)
  have h2 : Bornology.IsBounded (allEdgeTraces D) :=
    Bornology.isBounded_iUnion.mpr (fun e => (isCompact_Icc.image (D.curve e).continuous_toFun).isBounded)
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:Point)).mp (h1.union h2)
  exact ⟨max 1 R,lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    hR.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))⟩

/-- One single generic perturbation chooses all inner and outer triangle
corners. Any pair of distinct mesh corners defines a line avoiding the
finite forbidden set, not merely the sides of the original triangles. -/
structure GenericTriangleSystem (D : Drawing G) (C : ∀ e, (D.curve e).SimpleChain)
    (F : Set Point) where
  rays : VertexRayBalls D C
  corner : Option V × Fin 3 → Point
  positive : ∀ i, 0 < triangleDet (corner (i,0)) (corner (i,1)) (corner (i,2))
  center_inside : ∀ v, D.vertexPoint v ∈ openTriangle
    (corner (some v,0)) (corner (some v,1)) (corner (some v,2))
  inner_subset : ∀ v, closedTriangle (corner (some v,0)) (corner (some v,1))
      (corner (some v,2)) (positive (some v)).ne' ⊆
      Metric.closedBall (D.vertexPoint v) (rays.r v)
  outer_contains : allRayBalls rays ∪ allEdgeTraces D ⊆
    openTriangle (corner (none,0)) (corner (none,1)) (corner (none,2))
  corner_avoid : ∀ i, corner i ∉ F
  corner_injective : Function.Injective corner
  lines_generic : ∀ i j, i ≠ j → ∀ z ∈ F, triangleDet (corner i) (corner j) z ≠ 0
  triples_generic : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    triangleDet (corner i) (corner j) (corner k) ≠ 0
  corners_avoid_lines : ∀ i, ∀ x ∈ F, ∀ y ∈ F, x ≠ y → triangleDet x y (corner i) ≠ 0

theorem Drawing.exists_genericTriangleSystem (D : Drawing G)
    (C : ∀ e, (D.curve e).SimpleChain) (F : Set Point) (hF : F.Finite) :
    Nonempty (GenericTriangleSystem D C F) := by
  classical
  obtain ⟨T⟩ := D.exists_vertexRayBalls C
  obtain ⟨R,hR,hbound⟩ := exists_ray_balls_and_traces_bound T
  let A : Option V → Point := fun i => match i with
    | none => (-2*R,-2*R)
    | some v => smallCornerA (D.vertexPoint v) (T.r v)
  let B : Option V → Point := fun i => match i with
    | none => (6*R,-2*R)
    | some v => smallCornerB (D.vertexPoint v) (T.r v)
  let H : Option V → Point := fun i => match i with
    | none => (-2*R,6*R)
    | some v => smallCornerH (D.vertexPoint v) (T.r v)
  let P : Option V → Set Point := fun i => match i with
    | none => squareCorners R
    | some v => {D.vertexPoint v}
  have hp (i : Option V) : (P i).Finite := by
    cases i with
    | none => exact squareCorners_finite R
    | some v => exact Set.finite_singleton _
  have hgood (i : Option V) : 0 < triangleDet (A i) (B i) (H i) ∧
      P i ⊆ openTriangle (A i) (B i) (H i) := by
    cases i with
    | none => exact large_triangle_encloses_square R hR
    | some v =>
      obtain ⟨hh,hm⟩ := small_corner_triangle (D.vertexPoint v) (T.r v) (T.pos v)
      refine ⟨hh,?_⟩
      intro z hz
      have he : z = D.vertexPoint v := hz
      exact he.symm ▸ hm
  choose ε hε hstable using fun i => exists_triangle_perturbation_radius (A i) (B i) (H i)
    (hgood i).1 (P i) (hp i) (hgood i).2
  let δ : Option V → ℝ := fun i => match i with
    | none => ε none
    | some v => min (ε (some v)) (T.r v/4)
  have hδ (i : Option V) : 0 < δ i := by
    cases i with
    | none => exact hε none
    | some v => exact lt_min (hε _) (div_pos (T.pos v) (by norm_num))
  have hδle (i : Option V) : δ i ≤ ε i := by
    cases i with
    | none => exact le_rfl
    | some v => exact min_le_left _ _
  let p : Option V × Fin 3 → Point := fun k =>
    if k.2 = 0 then A k.1 else if k.2 = 1 then B k.1 else H k.1
  obtain ⟨f,hf,havoid,hinj,hlines,htrip,hforbid⟩ :=
    exists_generic_points_in_balls F hF p (fun k => δ k.1) (fun k => hδ k.1)
  have ha (i : Option V) : dist (f (i,0)) (A i) < δ i := by
    simpa [p,Metric.mem_ball] using hf (i,0)
  have hb (i : Option V) : dist (f (i,1)) (B i) < δ i := by
    simpa [p,Metric.mem_ball] using hf (i,1)
  have hh (i : Option V) : dist (f (i,2)) (H i) < δ i := by
    simpa [p,Metric.mem_ball] using hf (i,2)
  have hstable' (i : Option V) : 0 < triangleDet (f (i,0)) (f (i,1)) (f (i,2)) ∧
      P i ⊆ openTriangle (f (i,0)) (f (i,1)) (f (i,2)) :=
    hstable i _ _ _ ((ha i).trans_le (hδle i)) ((hb i).trans_le (hδle i)) ((hh i).trans_le (hδle i))
  refine ⟨⟨T,f,fun i => (hstable' i).1,?_,?_,?_,havoid,hinj,hlines,htrip,hforbid⟩⟩
  · intro v
    exact (hstable' (some v)).2 (by change D.vertexPoint v ∈ {D.vertexPoint v}; simp)
  · intro v
    have hδr : δ (some v) ≤ T.r v/4 := min_le_right _ _
    have hdist := small_corner_distances (D.vertexPoint v) (T.r v) (T.pos v)
    have hAm : f (some v,0) ∈ Metric.closedBall (D.vertexPoint v) (T.r v) := by
      apply Metric.mem_closedBall.mpr
      have h := dist_triangle (f (some v,0)) (A (some v)) (D.vertexPoint v)
      have hA : dist (A (some v)) (D.vertexPoint v) = T.r v/4 := hdist.1
      linarith [ha (some v),T.pos v]
    have hBm : f (some v,1) ∈ Metric.closedBall (D.vertexPoint v) (T.r v) := by
      apply Metric.mem_closedBall.mpr
      have h := dist_triangle (f (some v,1)) (B (some v)) (D.vertexPoint v)
      have hB : dist (B (some v)) (D.vertexPoint v) = T.r v/4 := hdist.2.1
      linarith [hb (some v),T.pos v]
    have hHm : f (some v,2) ∈ Metric.closedBall (D.vertexPoint v) (T.r v) := by
      apply Metric.mem_closedBall.mpr
      have h := dist_triangle (f (some v,2)) (H (some v)) (D.vertexPoint v)
      have hH : dist (H (some v)) (D.vertexPoint v) = T.r v/4 := hdist.2.2
      linarith [hh (some v),T.pos v]
    exact closedTriangle_subset_closedBall _ _ _ _ (hstable' _).1.ne' _ hAm hBm hHm
  · exact hbound.trans (closedBall_subset_of_squareCorners
      (openTriangle_convex _ _ _ (hstable' none).1.ne') R hR (hstable' none).2)


namespace GenericTriangleSystem
variable {F : Set Point}
variable (T : GenericTriangleSystem D C F)

def A (i : Option V) : Point := T.corner (i,0)
def B (i : Option V) : Point := T.corner (i,1)
def H (i : Option V) : Point := T.corner (i,2)

theorem corner0_ne_corner1 (i : Option V) : (i,(0:Fin 3)) ≠ (i,1) := by
  intro he
  have h := congrArg Prod.snd he
  norm_num at h

theorem corner1_ne_corner2 (i : Option V) : (i,(1:Fin 3)) ≠ (i,2) := by
  intro he
  have h := congrArg Prod.snd he
  norm_num at h

theorem corner2_ne_corner0 (i : Option V) : (i,(2:Fin 3)) ≠ (i,0) := by
  intro he
  have h := congrArg Prod.snd he
  norm_num at h

def toVertexTriangleSystem (hF : D.chainVertices C ⊆ F) : VertexTriangleSystem D C where
  A := fun v => T.A (some v)
  B := fun v => T.B (some v)
  H := fun v => T.H (some v)
  positive := fun v => T.positive (some v)
  center_inside := T.center_inside
  disjoint := by
    intro v w hne
    exact (T.rays.disjoint v w hne).mono (T.inner_subset v) (T.inner_subset w)
  nonincident_disjoint := by
    intro v e hv₁ hv₂
    apply Set.disjoint_left.mpr
    intro z hz he
    exact (Set.disjoint_left.mp (T.rays.trim v)) (T.inner_subset v hz)
      (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨e,hv₁,hv₂⟩,he⟩))))
  source_hit := fun e => T.rays.source_boundary_unique e _ _ _
    (T.positive (some e.source)).ne' (T.center_inside _) (T.inner_subset _)
  target_hit := fun e => T.rays.target_boundary_unique e _ _ _
    (T.positive (some e.target)).ne' (T.center_inside _) (T.inner_subset _)
  corners_avoid := by
    intro v e
    exact ⟨D.point_avoiding_chain_lines_notMem_trace C _ (fun x hx y hy hne =>
      T.corners_avoid_lines (some v,0) x (hF hx) y (hF hy) hne) e,
      D.point_avoiding_chain_lines_notMem_trace C _ (fun x hx y hy hne =>
      T.corners_avoid_lines (some v,1) x (hF hx) y (hF hy) hne) e,
      D.point_avoiding_chain_lines_notMem_trace C _ (fun x hx y hy hne =>
      T.corners_avoid_lines (some v,2) x (hF hx) y (hF hy) hne) e⟩
  sides_generic := by
    intro v z hz
    exact ⟨T.lines_generic _ _ (corner0_ne_corner1 (some v)) z (hF hz),
      T.lines_generic _ _ (corner1_ne_corner2 (some v)) z (hF hz),
      T.lines_generic _ _ (corner2_ne_corner0 (some v)) z (hF hz)⟩

theorem outer_contains_closed_inner (v : V) :
    closedTriangle (T.A (some v)) (T.B (some v)) (T.H (some v))
      (T.positive (some v)).ne' ⊆ openTriangle (T.A none) (T.B none) (T.H none) := by
  intro z hz
  exact T.outer_contains (Or.inl (Set.mem_iUnion.mpr ⟨v,T.inner_subset v hz⟩))

theorem outer_contains_trace (e : Edge G) :
    (D.curve e).closedTrace ⊆ openTriangle (T.A none) (T.B none) (T.H none) := by
  intro z hz
  exact T.outer_contains (Or.inr (Set.mem_iUnion.mpr ⟨e,hz⟩))

theorem corner_notMem_trace (hF : D.chainVertices C ⊆ F) (i : Option V × Fin 3)
    (e : Edge G) : T.corner i ∉ (D.curve e).closedTrace :=
  D.point_avoiding_chain_lines_notMem_trace C _ (fun x hx y hy hne =>
    T.corners_avoid_lines i x (hF hx) y (hF hy) hne) e

theorem candidate_segment_finite (hF : D.chainVertices C ⊆ F)
    (i j k : Option V × Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (e : Edge G) :
    ((D.curve e).cutHitParams (closedSegment (T.corner i) (T.corner j))).Finite :=
  (D.curve e).finite_segment_cutHits _ _ _
    (T.triples_generic i j k hij hjk hik) (C e).f (C e).n (C e).trace_eq
    (fun l hl => T.lines_generic i j hij _ (hF (D.chainVertex_mem C e l hl)))

theorem candidate_segment_transverse (hF : D.chainVertices C ⊆ F)
    (i j k : Option V × Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (D.mapPlane (triangleChart (T.corner i) (T.corner j) (T.corner k)
      (T.triples_generic i j k hij hjk hik))).StrongHorizontalTransverse 0 1 := by
  intro e t ht hm
  rw [← triangleChart_base _ _ _ (T.triples_generic i j k hij hjk hik)] at hm
  obtain ⟨z,hz,he⟩ := hm
  have he' : z = (D.curve e).toFun t :=
    (triangleChart _ _ _ (T.triples_generic i j k hij hjk hik)).injective he
  exact (D.curve e).transverse_segment_of_generic _ _ _
    (T.triples_generic i j k hij hjk hik) (C e).f (C e).n (C e).trace_eq
    (fun l hl => T.lines_generic i j hij _ (hF (D.chainVertex_mem C e l hl))) t ht (he' ▸ hz)

end GenericTriangleSystem
end PSS.Topology

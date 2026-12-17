module

public import PSS.Topology.ActualMeshEventOrder

@[expose] public section

noncomputable section
namespace PSS.Topology

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

theorem corner_mem_own_closed (i : Option V × Fin 3) :
    T.corner i ∈ T.triangleClosed i.1 :=
  T.boundarySide_subset_closed i (closedSegment_left _ _)

theorem corner_mem_meshRegion (i : Option V × Fin 3) :
    T.corner i ∈ T.meshRegion :=
  T.boundarySide_subset_meshRegion i (closedSegment_left _ _)

theorem corner_mem_inner_closed_iff (i : Option V × Fin 3) (v : V) :
    T.corner i ∈ T.triangleClosed (some v) ↔ i.1 = some v := by
  constructor
  · intro hi
    rcases i with ⟨i,k⟩
    cases i with
    | none =>
      exact False.elim ((Set.disjoint_left.mp
        (T.boundarySide_disjoint_own_open (none,k))) (closedSegment_left _ _)
        (T.outer_contains_closed_inner v hi))
    | some w =>
      by_contra hne
      exact (Set.disjoint_left.mp (T.inner_closed_disjoint w v
        (fun he => hne (congrArg some he)))) (T.corner_mem_own_closed (some w,k)) hi
  · intro he
    have hi := T.corner_mem_own_closed i
    rwa [he] at hi

/-- Distinct corners of one triangle determine one of its boundary
segments, in either orientation. -/
theorem same_triangle_segment_boundary (i j : Option V × Fin 3)
    (hij : i ≠ j) (h : i.1 = j.1) :
    closedSegment (T.corner i) (T.corner j) ∈ T.boundarySegments := by
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  change i=j at h
  subst j
  have hkl : k ≠ l := fun he => hij (congrArg (fun x => (i,x)) he)
  fin_cases k <;> fin_cases l <;> try contradiction
  all_goals
    first
    | exact ⟨(i,0),rfl⟩
    | exact ⟨(i,1),rfl⟩
    | exact ⟨(i,2),rfl⟩
    | exact ⟨(i,0),closedSegment_symm _ _⟩
    | exact ⟨(i,1),closedSegment_symm _ _⟩
    | exact ⟨(i,2),closedSegment_symm _ _⟩

theorem corner_segment_subset_outer (i j : Option V × Fin 3) :
    closedSegment (T.corner i) (T.corner j) ⊆ T.triangleClosed none := by
  rw [closedSegment_eq_segment]
  apply (closedTriangle_convex _ _ _ (T.positive none).ne').segment_subset
  · exact (T.corner_mem_meshRegion i).1
  · exact (T.corner_mem_meshRegion j).1

/-- If a chord passes through a hole's open interior and one endpoint
is outside the hole's closed triangle, it crosses a boundary side at a
noncorner point of the chord. -/
theorem chord_crosses_hole_boundary_of_inside_outside
    (i j : Option V × Fin 3) (hij : i ≠ j) (v : V)
    (x : Point) (hx : x ∈ closedSegment (T.corner i) (T.corner j))
    (hxo : x ∈ T.triangleOpen (some v))
    (hout : T.corner j ∉ T.triangleClosed (some v)) :
    ∃ k : Fin 3, ∃ z, z ∈ closedSegment (T.corner i) (T.corner j) ∧
      z ∈ T.boundarySide (some v,k) ∧ z ∉ Set.range T.corner := by
  obtain ⟨t,ht,hb,_,_⟩ := segment_unique_triangle_exit
    (T.A (some v)) (T.B (some v)) (T.H (some v)) x (T.corner j)
    (T.positive (some v)).ne' hxo hout
  let z := segmentPoint x (T.corner j) t
  have hz : z ∈ closedSegment (T.corner i) (T.corner j) := by
    rw [closedSegment_eq_segment]
    apply (convex_segment (𝕜 := ℝ) (T.corner i) (T.corner j)).segment_subset
      (by rwa [← closedSegment_eq_segment]) (by rw [← closedSegment_eq_segment]; exact closedSegment_right _ _)
    rw [← closedSegment_eq_segment]
    exact ⟨t,Set.Ioo_subset_Icc_self ht,rfl⟩
  have hxj : x ≠ T.corner j := by
    intro he
    exact hout (openTriangle_subset_closedTriangle _ _ _ (T.positive (some v)).ne' (he ▸ hxo))
  have hzi : z ≠ T.corner i := by
    obtain ⟨s,hs,he⟩ := hx
    have hst : z = segmentPoint (T.corner i) (T.corner j) ((1-t)*s+t) := by
      dsimp [z]
      rw [← he]
      apply Prod.ext <;> simp [segmentPoint] <;> ring
    intro hez
    have hp := segmentPoint_injective _ _ (fun h => hij (T.corner_injective h))
      (hst.symm.trans (hez.trans (segmentPoint_zero _ _).symm))
    have hpos : 0 < (1-t)*s+t :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) hs.1) ht.1
    linarith
  have hzj : z ≠ T.corner j := by
    intro he
    have he' := segmentPoint_injective x (T.corner j) hxj (he.trans (segmentPoint_one _ _).symm)
    exact ht.2.ne he'
  have hzn := T.interior_segment_notMem_corners i j hij hz hzi hzj
  have hb' : z ∈ closedSegment (T.A (some v)) (T.B (some v)) ∪
      closedSegment (T.B (some v)) (T.H (some v)) ∪
      closedSegment (T.H (some v)) (T.A (some v)) :=
    (closedTriangle_diff_openTriangle _ _ _ (T.positive (some v)).ne') ▸ hb
  rcases hb' with (hb' | hb') | hb'
  · exact ⟨0,z,hz,hb',hzn⟩
  · exact ⟨1,z,hz,hb',hzn⟩
  · exact ⟨2,z,hz,hb',hzn⟩

/-- A corner chord that does not cross any boundary side is
automatically contained in the holed polygon. Thus the region
restriction in the maximal mesh does not prevent global maximality. -/
theorem chord_candidate_of_boundary_compatible
    (i j : Option V × Fin 3) (hij : i ≠ j)
    (H : ∀ s ∈ T.boundarySegments,
      closedSegment (T.corner i) (T.corner j) ≠ s →
      T.sideCompatibility (closedSegment (T.corner i) (T.corner j)) s) :
    closedSegment (T.corner i) (T.corner j) ∈ T.candidateSegments := by
  by_cases hb : closedSegment (T.corner i) (T.corner j) ∈ T.boundarySegments
  · exact T.boundarySegments_subset_candidateSegments hb
  refine ⟨⟨i,j,hij,rfl⟩,?_⟩
  intro x hx
  refine ⟨T.corner_segment_subset_outer i j hx,?_⟩
  intro hhole
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hhole
  have notBoth : ¬ (T.corner i ∈ T.triangleClosed (some v) ∧
      T.corner j ∈ T.triangleClosed (some v)) := by
    rintro ⟨hi,hj⟩
    exact hb (T.same_triangle_segment_boundary i j hij
      ((T.corner_mem_inner_closed_iff i v).mp hi |>.trans ((T.corner_mem_inner_closed_iff j v).mp hj).symm))
  have hOut : T.corner j ∉ T.triangleClosed (some v) ∨
      T.corner i ∉ T.triangleClosed (some v) := by
    by_contra! hh
    exact notBoth ⟨hh.2,hh.1⟩
  rcases hOut with hOut | hOut
  · obtain ⟨k,z,hz,hside,hzn⟩ := T.chord_crosses_hole_boundary_of_inside_outside i j hij v x hx hv hOut
    have hs : T.boundarySide (some v,k) ∈ T.boundarySegments := ⟨(some v,k),rfl⟩
    exact hzn (H _ hs (fun he => hb (he ▸ hs)) ⟨hz,hside⟩)
  · have hx' : x ∈ closedSegment (T.corner j) (T.corner i) := by rwa [closedSegment_symm]
    obtain ⟨k,z,hz,hside,hzn⟩ := T.chord_crosses_hole_boundary_of_inside_outside j i hij.symm v x hx' hv hOut
    have hs : T.boundarySide (some v,k) ∈ T.boundarySegments := ⟨(some v,k),rfl⟩
    rw [closedSegment_symm] at hz
    exact hzn (H _ hs (fun he => hb (he ▸ hs)) ⟨hz,hside⟩)

/-- Global saturation: every compatible chord of the finite vertex set
is already selected. The hole boundaries are now ordinary selected
triangular cycles, so the remaining problem is the usual convex-hull
triangulation of a finite point set in general position. -/
theorem maximal_mesh_global_saturation (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (i j : Option V × Fin 3) (hij : i ≠ j)
    (H : ∀ s ∈ M, closedSegment (T.corner i) (T.corner j) ≠ s →
      T.sideCompatibility (closedSegment (T.corner i) (T.corner j)) s) :
    closedSegment (T.corner i) (T.corner j) ∈ M := by
  by_contra hn
  have hc := T.chord_candidate_of_boundary_compatible i j hij
    (fun s hs hne => H s (hB hs) hne)
  obtain ⟨s,hs,z,hz,hsz,hzn⟩ := hmax _ hc hn
  exact hzn (H s hs (fun he => hn (he ▸ hs)) ⟨hz,hsz⟩)

end GenericTriangleSystem
end PSS.Topology

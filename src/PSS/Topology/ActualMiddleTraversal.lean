module

public import PSS.Topology.NormalizedBoundaryPhases

@[expose] public section
noncomputable section
namespace PSS.Topology
variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)
variable {D' : Drawing G}

theorem normalized_outer_contains (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M)
    (hsub : M ⊆ T.candidateSegments) (hv : D'.vertexPoint = D.vertexPoint)
    (hg : D'.CutGermSubset D (meshCuts M)) (e : Edge G) :
    ∀ u ∈ Set.Icc (0:ℝ) 1, (D'.curve e).toFun u ∈ T.triangleOpen none := by
  let f := (D'.curve e).toFun
  have hf := (D'.curve e).continuous_toFun
  have havoid (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : f u ∉ triangleBoundary (T.A none) (T.B none) (T.H none) := by
    intro hm
    have he := (T.boundaryHit_inherited M hB hsub hv hg e none u hu hm).2
    have ho := T.outer_contains_trace e ⟨u,hu,rfl⟩
    have hb : (D.curve e).toFun u ∈ closedTriangle (T.A none) (T.B none) (T.H none) (T.positive none).ne' \ openTriangle (T.A none) (T.B none) (T.H none) :=
      (closedTriangle_diff_openTriangle _ _ _ _).symm ▸ (he ▸ hm)
    exact hb.2 ho
  have hstart : f 0 = D.vertexPoint e.source := (D'.curve_start e).trans (congrFun hv e.source)
  have h0 : f 0 ∈ T.triangleOpen none := hstart.symm ▸ T.outer_contains_closed_inner e.source
    (openTriangle_subset_closedTriangle _ _ _ _ (T.center_inside e.source))
  exact triangle_membership_constant isPreconnected_Icc f hf _ _ _ (T.positive none).ne' havoid (by norm_num) h0

theorem normalized_nonincident_avoid (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M)
    (hsub : M ⊆ T.candidateSegments) (hv : D'.vertexPoint = D.vertexPoint)
    (hg : D'.CutGermSubset D (meshCuts M)) (hF : D.chainVertices C ⊆ F)
    (e : Edge G) (v : V) (hs : v ≠ e.source) (ht : v ≠ e.target) :
    ∀ u ∈ Set.Icc (0:ℝ) 1, (D'.curve e).toFun u ∉ T.triangleOpen (some v) := by
  let f := (D'.curve e).toFun
  have hf := (D'.curve e).continuous_toFun
  have havoid (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : f u ∉ triangleBoundary (T.A (some v)) (T.B (some v)) (T.H (some v)) := by
    intro hm
    have he := (T.boundaryHit_inherited M hB hsub hv hg e (some v) u hu hm).2
    exact (Set.disjoint_left.mp ((T.toVertexTriangleSystem hF).nonincident_disjoint v e hs ht))
      (triangleBoundary_subset_closedTriangle _ _ _ _ (he ▸ hm)) ⟨u,hu,rfl⟩
  have h0 := (T.normalized_endpoint_outside hv e v).1 hs
  intro u hu hm
  exact h0 (openTriangle_subset_closedTriangle _ _ _ _
    (triangle_membership_constant isPreconnected_Icc f hf _ _ _ (T.positive (some v)).ne' havoid hu hm 0 (by norm_num)))

/-- Every edge has a distinguished middle traversal in the holed region;
all cut hits occur in its closed parameter interval. -/
theorem normalized_middle_traversal (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M)
    (hsub : M ⊆ T.candidateSegments) (hv : D'.vertexPoint = D.vertexPoint)
    (hg : D'.CutGermSubset D (meshCuts M)) (hF : D.chainVertices C ⊆ F)
    (e : Edge G) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧
      (D'.curve e).toFun s ∈ triangleBoundary (T.A (some e.source)) (T.B (some e.source)) (T.H (some e.source)) ∧
      (D'.curve e).toFun t ∈ triangleBoundary (T.A (some e.target)) (T.B (some e.target)) (T.H (some e.target)) ∧
      (∀ u ∈ Set.Icc s t, (D'.curve e).toFun u ∈ T.meshRegion) ∧
      (∀ u ∈ (D'.curve e).cutHitParams (meshCuts M), u ∈ Set.Icc s t) := by
  obtain ⟨s,t,hs,hst,ht,hsb,htb,hsu,htu,hspre,htpost,hspost,htpre⟩ :=
    T.normalized_endpoint_phases M hB hsub hv hg hF e
  let f := (D'.curve e).toFun
  have hsb' : f s ∉ T.triangleOpen (some e.source) := by
    have hb : f s ∈ closedTriangle (T.A (some e.source)) (T.B (some e.source)) (T.H (some e.source))
      (T.positive (some e.source)).ne' \ openTriangle (T.A (some e.source)) (T.B (some e.source)) (T.H (some e.source)) :=
      (closedTriangle_diff_openTriangle _ _ _ _).symm ▸ hsb
    exact hb.2
  have htb' : f t ∉ T.triangleOpen (some e.target) := by
    have hb : f t ∈ closedTriangle (T.A (some e.target)) (T.B (some e.target)) (T.H (some e.target))
      (T.positive (some e.target)).ne' \ openTriangle (T.A (some e.target)) (T.B (some e.target)) (T.H (some e.target)) :=
      (closedTriangle_diff_openTriangle _ _ _ _).symm ▸ htb
    exact hb.2
  refine ⟨s,t,hs,hst,ht,hsb,htb,?_,?_⟩
  · intro u hu
    have hu01 : u ∈ Set.Icc (0:ℝ) 1 := ⟨hs.le.trans hu.1,hu.2.trans ht.le⟩
    refine ⟨openTriangle_subset_closedTriangle _ _ _ _ (T.normalized_outer_contains M hB hsub hv hg e u hu01),?_⟩
    intro h
    obtain ⟨v,hv'⟩ := Set.mem_iUnion.mp h
    by_cases hvs : v = e.source
    · subst v
      rcases eq_or_lt_of_le hu.1 with he | he
      · exact hsb' (he ▸ hv')
      · exact hspost u ⟨he,hu01.2⟩ hv'
    by_cases hvt : v = e.target
    · subst v
      rcases eq_or_lt_of_le hu.2 with he | he
      · exact htb' (he ▸ hv')
      · exact htpre u ⟨hu01.1,he⟩ hv'
    exact T.normalized_nonincident_avoid M hB hsub hv hg hF e v hvs hvt u hu01 hv'
  · intro u hu
    have hm : f u ∈ T.meshRegion := by
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hu.2
      exact (hsub a.property).2 ha
    constructor
    · by_contra! hn
      exact hm.2 (Set.mem_iUnion.mpr ⟨e.source,hspre u ⟨hu.1.1.le,hn⟩⟩)
    · by_contra! hn
      exact hm.2 (Set.mem_iUnion.mpr ⟨e.target,htpost u ⟨hn,hu.1.2.le⟩⟩)

/-- An interval of the middle traversal with no cut hit lies in a
single actual selected triangle, including its boundary endpoints
in the corresponding closed triangle. -/
theorem cut_free_interval_face (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (e : Edge G) (a b : ℝ) (hab : a < b)
    (hreg : ∀ u ∈ Set.Ioo a b, (D'.curve e).toFun u ∈ T.meshRegion)
    (hfree : ∀ u ∈ Set.Ioo a b, (D'.curve e).toFun u ∉ meshCuts M) :
    ∃ i j k : Corner (V := V),
      ∃ hdet : 0 < triangleDet (T.corner i) (T.corner j) (T.corner k),
      T.EmptyFace M i j k ∧
      openTriangle (T.corner i) (T.corner j) (T.corner k) ⊆ T.meshRegion ∧
      (∀ u ∈ Set.Ioo a b, (D'.curve e).toFun u ∈ openTriangle (T.corner i) (T.corner j) (T.corner k)) ∧
      (∀ u ∈ Set.Icc a b, (D'.curve e).toFun u ∈ closedTriangle (T.corner i) (T.corner j) (T.corner k) hdet.ne') := by
  let f := (D'.curve e).toFun
  let u := (a+b)/2
  have hu : u ∈ Set.Ioo a b := ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
  obtain ⟨i,j,k,hdet,hAB,hAC,hBC,hno,hinside,huO⟩ :=
    T.maximal_mesh_face_coverage M hB hM hsub hcompat hmax (f u) (hreg u hu) (hfree u hu)
  have hbd := T.selected_triangle_boundary_subset_meshCuts M i j k hAB hAC hBC
  have hall := triangle_membership_constant isPreconnected_Ioo f (D'.curve e).continuous_toFun
    _ _ _ hdet.ne' (fun t ht hm => hfree t ht (hbd hm)) hu huO
  exact ⟨i,j,k,hdet,⟨hdet,hAB,hAC,hBC,hno⟩,hinside,hall,
    triangle_closed_interval_of_open_interval f (D'.curve e).continuous_toFun _ _ _ hdet.ne' hab hall⟩

end GenericTriangleSystem
end PSS.Topology

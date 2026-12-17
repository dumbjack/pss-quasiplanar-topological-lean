module

public import PSS.Topology.TrianglePathIntervals

@[expose] public section
noncomputable section
namespace PSS.Topology

theorem exists_triangle_boundary_between_reverse (f : ℝ → Point) (hf : Continuous f)
    (A B C : Point) (hd : triangleDet A B C ≠ 0) {s t : ℝ} (hst : s < t)
    (hout : f s ∉ closedTriangle A B C hd) (hin : f t ∈ openTriangle A B C) :
    ∃ u ∈ Set.Ioo s t, f u ∈ triangleBoundary A B C := by
  let g := triangleMargin A B C hd ∘ f
  have hg : Continuous g := (triangleMargin_continuous A B C hd).comp hf
  have hgs : g s < 0 := lt_of_not_ge (fun h => hout ((triangleMargin_nonneg_iff A B C (f s) hd).mp h))
  have hgt : 0 < g t := (triangleMargin_pos_iff A B C (f t) hd).mpr hin
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hst.le hg.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g s) (g t) from ⟨hgs.le,hgt.le⟩)
  refine ⟨u,⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩,
    (triangleMargin_zero_iff A B C (f u) hd).mp he⟩
  · intro h; rw [h] at hgs; linarith
  · intro h; rw [← h] at hgt; linarith

theorem unique_boundary_phase (f : ℝ → Point) (hf : Continuous f)
    (A B C : Point) (hd : triangleDet A B C ≠ 0)
    {s : ℝ} (hs : 0 < s ∧ s < 1)
    (huniq : ∀ t ∈ Set.Icc (0:ℝ) 1, f t ∈ triangleBoundary A B C → t = s) :
    (f 0 ∈ openTriangle A B C →
      ∀ t ∈ Set.Ico (0:ℝ) s, f t ∈ openTriangle A B C) ∧
    (f 1 ∈ openTriangle A B C →
      ∀ t ∈ Set.Ioc s 1, f t ∈ openTriangle A B C) ∧
    (f 0 ∉ openTriangle A B C →
      ∀ t ∈ Set.Ico (0:ℝ) s, f t ∉ openTriangle A B C) ∧
    (f 1 ∉ openTriangle A B C →
      ∀ t ∈ Set.Ioc s 1, f t ∉ openTriangle A B C) := by
  have hl (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) s) : f t ∉ triangleBoundary A B C :=
    fun h => ht.2.ne (huniq t ⟨ht.1,ht.2.le.trans hs.2.le⟩ h)
  have hr (t : ℝ) (ht : t ∈ Set.Ioc s 1) : f t ∉ triangleBoundary A B C :=
    fun h => ht.1.ne' (huniq t ⟨hs.1.le.trans ht.1.le,ht.2⟩ h)
  exact ⟨fun h => triangle_membership_constant isPreconnected_Ico f hf A B C hd hl ⟨le_rfl,hs.1⟩ h,
    fun h => triangle_membership_constant isPreconnected_Ioc f hf A B C hd hr ⟨hs.2,le_rfl⟩ h,
    fun h t ht h' => h (triangle_membership_constant isPreconnected_Ico f hf A B C hd hl ht h' 0 ⟨le_rfl,hs.1⟩),
    fun h t ht h' => h (triangle_membership_constant isPreconnected_Ioc f hf A B C hd hr ht h' 1 ⟨hs.2,le_rfl⟩)⟩

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)
variable {D' : Drawing G}

theorem boundaryHit_inherited (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M)
    (hsub : M ⊆ T.candidateSegments) (hv : D'.vertexPoint = D.vertexPoint)
    (hg : D'.CutGermSubset D (meshCuts M)) (e : Edge G)
    (i : Option V) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hm : (D'.curve e).toFun t ∈ triangleBoundary (T.A i) (T.B i) (T.H i)) :
    IsInteriorParam t ∧ (D'.curve e).toFun t = (D.curve e).toFun t := by
  have hmM := T.triangleBoundary_subset_meshCuts M hB i hm
  have hvertex (v : V) : D'.vertexPoint v ∉ meshCuts M := by
    intro h
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp h
    exact T.vertex_notMem_meshRegion v ((hsub s.property).2 (hv ▸ hs))
  have hti : IsInteriorParam t := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
    · intro he
      apply hvertex e.source
      rw [← D'.curve_start]
      change (D'.curve e).toFun 0 ∈ meshCuts M
      simpa only [← he] using hmM
    · intro he
      apply hvertex e.target
      rw [← D'.curve_finish]
      change (D'.curve e).toFun 1 ∈ meshCuts M
      simpa only [he] using hmM
  obtain ⟨ε,hε,he⟩ := hg e t ⟨hti,hmM⟩
  exact ⟨hti,he t ⟨by linarith,by linarith⟩⟩

theorem normalized_corner_avoid (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M)
    (hsub : M ⊆ T.candidateSegments) (hv : D'.vertexPoint = D.vertexPoint)
    (hg : D'.CutGermSubset D (meshCuts M)) (hF : D.chainVertices C ⊆ F)
    (e : Edge G) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (D'.curve e).toFun t ∉ Set.range T.corner := by
  rintro ⟨i,he⟩
  have hm : (D'.curve e).toFun t ∈ triangleBoundary (T.A i.1) (T.B i.1) (T.H i.1) :=
    he ▸ T.boundarySide_subset_triangleBoundary i (closedSegment_left _ _)
  have h := T.boundaryHit_inherited M hB hsub hv hg e i.1 t ht hm
  exact T.corner_notMem_trace hF i e ⟨t,ht,h.2.symm.trans he.symm⟩

theorem normalized_boundary_parameter_unique (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M)
    (hsub : M ⊆ T.candidateSegments) (hv : D'.vertexPoint = D.vertexPoint)
    (hg : D'.CutGermSubset D (meshCuts M)) (e : Edge G) (v : V)
    (huniq : ∃! z, z ∈ (D.curve e).closedTrace ∧
      z ∈ triangleBoundary (T.A (some v)) (T.B (some v)) (T.H (some v)))
    {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hms : (D'.curve e).toFun s ∈ triangleBoundary (T.A (some v)) (T.B (some v)) (T.H (some v)))
    (hmt : (D'.curve e).toFun t ∈ triangleBoundary (T.A (some v)) (T.B (some v)) (T.H (some v))) :
    s = t := by
  obtain ⟨z,hz,hzuniq⟩ := huniq
  have he := (T.boundaryHit_inherited M hB hsub hv hg e (some v) s hs hms).2
  have hf := (T.boundaryHit_inherited M hB hsub hv hg e (some v) t ht hmt).2
  have h1 := hzuniq _ ⟨⟨s,hs,rfl⟩,he ▸ hms⟩
  have h2 := hzuniq _ ⟨⟨t,ht,rfl⟩,hf ▸ hmt⟩
  exact (D'.curve e).injective_on_unit hs ht (he.trans (h1.trans (h2.symm.trans hf.symm)))

theorem normalized_endpoint_outside (hv : D'.vertexPoint = D.vertexPoint)
    (e : Edge G) (v : V) :
    (v ≠ e.source → (D'.curve e).toFun 0 ∉ T.triangleClosed (some v)) ∧
    (v ≠ e.target → (D'.curve e).toFun 1 ∉ T.triangleClosed (some v)) := by
  have hstart : (D'.curve e).toFun 0 = D.vertexPoint e.source := (D'.curve_start e).trans (congrFun hv e.source)
  have hfinish : (D'.curve e).toFun 1 = D.vertexPoint e.target := (D'.curve_finish e).trans (congrFun hv e.target)
  refine ⟨fun hn hm => ?_,fun hn hm => ?_⟩
  · exact (Set.disjoint_left.mp (T.inner_closed_disjoint e.source v hn.symm))
      (openTriangle_subset_closedTriangle _ _ _ (T.positive (some e.source)).ne' (T.center_inside e.source))
      (hstart ▸ hm)
  · exact (Set.disjoint_left.mp (T.inner_closed_disjoint e.target v hn.symm))
      (openTriangle_subset_closedTriangle _ _ _ (T.positive (some e.target)).ne' (T.center_inside e.target))
      (hfinish ▸ hm)

/-- Source and target exits survive normalization, each uniquely,
in the correct order. Between them the actual arc avoids both holes. -/
theorem normalized_endpoint_phases (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M)
    (hsub : M ⊆ T.candidateSegments) (hv : D'.vertexPoint = D.vertexPoint)
    (hg : D'.CutGermSubset D (meshCuts M)) (hF : D.chainVertices C ⊆ F)
    (e : Edge G) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧
      (D'.curve e).toFun s ∈ triangleBoundary (T.A (some e.source)) (T.B (some e.source)) (T.H (some e.source)) ∧
      (D'.curve e).toFun t ∈ triangleBoundary (T.A (some e.target)) (T.B (some e.target)) (T.H (some e.target)) ∧
      (∀ u ∈ Set.Icc (0:ℝ) 1, (D'.curve e).toFun u ∈ triangleBoundary (T.A (some e.source)) (T.B (some e.source)) (T.H (some e.source)) → u = s) ∧
      (∀ u ∈ Set.Icc (0:ℝ) 1, (D'.curve e).toFun u ∈ triangleBoundary (T.A (some e.target)) (T.B (some e.target)) (T.H (some e.target)) → u = t) ∧
      (∀ u ∈ Set.Ico (0:ℝ) s, (D'.curve e).toFun u ∈ T.triangleOpen (some e.source)) ∧
      (∀ u ∈ Set.Ioc t 1, (D'.curve e).toFun u ∈ T.triangleOpen (some e.target)) ∧
      (∀ u ∈ Set.Ioc s 1, (D'.curve e).toFun u ∉ T.triangleOpen (some e.source)) ∧
      (∀ u ∈ Set.Ico (0:ℝ) t, (D'.curve e).toFun u ∉ T.triangleOpen (some e.target)) := by
  let f := (D'.curve e).toFun
  have hf := (D'.curve e).continuous_toFun
  have hstart : f 0 = D.vertexPoint e.source := (D'.curve_start e).trans (congrFun hv e.source)
  have hfinish : f 1 = D.vertexPoint e.target := (D'.curve_finish e).trans (congrFun hv e.target)
  have hs0 : f 0 ∈ T.triangleOpen (some e.source) := hstart.symm ▸ T.center_inside e.source
  have ht1 : f 1 ∈ T.triangleOpen (some e.target) := hfinish.symm ▸ T.center_inside e.target
  have hs1 := (T.normalized_endpoint_outside hv e e.source).2 e.source_ne_target
  have ht0 := (T.normalized_endpoint_outside hv e e.target).1 e.source_ne_target.symm
  obtain ⟨s,hs,hsb⟩ := exists_triangle_boundary_between f hf _ _ _ (T.positive (some e.source)).ne'
    (show (0:ℝ)<1 by norm_num) hs0 hs1
  obtain ⟨t,ht,htb⟩ := exists_triangle_boundary_between_reverse f hf _ _ _ (T.positive (some e.target)).ne'
    (show (0:ℝ)<1 by norm_num) ht0 ht1
  have hsu (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1)
      (hm : f u ∈ triangleBoundary (T.A (some e.source)) (T.B (some e.source)) (T.H (some e.source))) : u=s :=
    T.normalized_boundary_parameter_unique M hB hsub hv hg e e.source ((T.toVertexTriangleSystem hF).source_hit e)
      hu (Set.Ioo_subset_Icc_self hs) hm hsb
  have htu (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1)
      (hm : f u ∈ triangleBoundary (T.A (some e.target)) (T.B (some e.target)) (T.H (some e.target))) : u=t :=
    T.normalized_boundary_parameter_unique M hB hsub hv hg e e.target ((T.toVertexTriangleSystem hF).target_hit e)
      hu (Set.Ioo_subset_Icc_self ht) hm htb
  have hsp := unique_boundary_phase f hf _ _ _ (T.positive (some e.source)).ne' hs hsu
  have htp := unique_boundary_phase f hf _ _ _ (T.positive (some e.target)).ne' ht htu
  have hsn := hsp.2.2.2 (fun hm => hs1 (openTriangle_subset_closedTriangle _ _ _ _ hm))
  have htn := htp.2.2.1 (fun hm => ht0 (openTriangle_subset_closedTriangle _ _ _ _ hm))
  have hst : s < t := by
    by_contra! hn
    have hsc := triangleBoundary_subset_closedTriangle _ _ _ (T.positive (some e.source)).ne' hsb
    have htc : f s ∈ T.triangleClosed (some e.target) := by
      rcases eq_or_lt_of_le hn with he | he
      · exact he ▸ triangleBoundary_subset_closedTriangle _ _ _ (T.positive (some e.target)).ne' htb
      · exact openTriangle_subset_closedTriangle _ _ _ _ (htp.2.1 ht1 s ⟨he,hs.2.le⟩)
    exact (Set.disjoint_left.mp (T.inner_closed_disjoint e.source e.target e.source_ne_target)) hsc htc
  exact ⟨s,t,hs.1,hst,ht.2,hsb,htb,hsu,htu,hsp.1 hs0,htp.2.1 ht1,hsn,htn⟩

end GenericTriangleSystem
end PSS.Topology

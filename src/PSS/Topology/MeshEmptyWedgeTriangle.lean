module

public import PSS.Topology.MeshWedgeVisibility

@[expose] public section

noncomputable section
namespace PSS.Topology

theorem chart_pos_of_opposite_nonendpoint {A B C z : Point}
    (hd : triangleDet A B C ≠ 0) (hz : z ∈ closedSegment B C)
    (hB : z ≠ B) (hC : z ≠ C) :
    0 < (triangleChart A B C hd z).1 ∧ 0 < (triangleChart A B C hd z).2 := by
  obtain ⟨t,ht,rfl⟩ := hz
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    intro he
    apply hB
    rw [← he,segmentPoint_zero])
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
    intro he
    apply hC
    rw [he,segmentPoint_one])
  rw [triangleChart_segmentPoint,triangleChart_B,triangleChart_C]
  simpa [segmentPoint] using And.intro (sub_pos.mpr ht1) ht0

/-- Moving a little from the relative interior of the opposite side
toward a point of strictly smaller height enters the open triangle. -/
theorem exists_enter_triangle_toward_lower {A B C z Q : Point}
    (hd : triangleDet A B C ≠ 0)
    (hz : z ∈ closedSegment B C) (hB : z ≠ B) (hC : z ≠ C)
    (hQ : triangleHeight A B C hd Q < 1) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, segmentPoint z Q t ∈ openTriangle A B C := by
  let φ := triangleChart A B C hd
  let f := fun t : ℝ => φ (segmentPoint z Q t)
  let U : Set ℝ := {t | 0 < (f t).1 ∧ 0 < (f t).2}
  have hf : Continuous f := φ.continuous.comp (by unfold segmentPoint; fun_prop)
  have hU : IsOpen U :=
    (isOpen_lt (f := fun _ : ℝ => (0:ℝ)) continuous_const hf.fst).inter
      (isOpen_lt (f := fun _ : ℝ => (0:ℝ)) continuous_const hf.snd)
  have h0 : (0:ℝ) ∈ U := by
    change 0 < (φ (segmentPoint z Q 0)).1 ∧ 0 < (φ (segmentPoint z Q 0)).2
    rw [segmentPoint_zero]
    exact chart_pos_of_opposite_nonendpoint hd hz hB hC
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp hU 0 h0
  let t := min ε 1/2
  have ht : 0 < t := by dsimp [t]; positivity
  have htε : t < ε := by
    have h := min_le_left ε (1:ℝ)
    dsimp [t] at ht ⊢
    linarith
  have ht1 : t < 1 := by
    have h := min_le_right ε (1:ℝ)
    dsimp [t] at ht ⊢
    linarith
  have htu := hs (show t ∈ Metric.ball (0:ℝ) ε from by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact htε)
  refine ⟨t,⟨ht,ht1⟩,(mem_openTriangle_iff_chart _ _ _ _ hd).mpr ⟨htu.1,htu.2,?_⟩⟩
  change triangleHeight A B C hd (segmentPoint z Q t) < 1
  rw [triangleHeight_affine,triangleHeight_eq_one_of_mem_opposite hd hz]
  have h := mul_lt_mul_of_pos_left hQ ht
  nlinarith

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

/-- An empty angular wedge between selected rays is not crossed by
any selected segment: an interior hit forces a lower endpoint in the
triangle, or a selected ray issuing from i. -/
theorem selected_segments_avoid_empty_wedge (M : Set (Set Point))
    (hsub : M ⊆ T.candidateSegments)
    (hcompat : M.Pairwise T.sideCompatibility)
    (hsat : ∀ i j : Corner (V := V), i ≠ j →
      (∀ s ∈ M, closedSegment (T.corner i) (T.corner j) ≠ s →
        T.sideCompatibility (closedSegment (T.corner i) (T.corner j)) s) →
      closedSegment (T.corner i) (T.corner j) ∈ M)
    (i j k : Corner (V := V))
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hAB : closedSegment (T.corner i) (T.corner j) ∈ M)
    (hAC : closedSegment (T.corner i) (T.corner k) ∈ M)
    (hW : ∀ l : Corner (V := V), closedSegment (T.corner i) (T.corner l) ∈ M →
      Disjoint (closedSegment (T.corner i) (T.corner l))
        (openTriangle (T.corner i) (T.corner j) (T.corner k))) :
    ∀ s ∈ M, Disjoint s (openTriangle (T.corner i) (T.corner j) (T.corner k)) := by
  have hno := T.no_interior_corner_of_empty_selected_wedge M hsub hcompat hsat
    i j k hij hjk hik hAB hAC (fun l hl hs =>
      (Set.disjoint_left.mp (hW l hs)) (closedSegment_right _ _) hl)
  intro s hs
  apply Set.disjoint_left.mpr
  intro z hz hzo
  obtain ⟨⟨u,v,huv,rfl⟩,_⟩ := hsub hs
  rcases exists_lower_endpoint (T.triples_generic i j k hij hjk hik) hz with h | h
  · have hs' : closedSegment (T.corner v) (T.corner u) ∈ M := by rwa [closedSegment_symm]
    have hz' : z ∈ closedSegment (T.corner v) (T.corner u) := by rwa [closedSegment_symm]
    rcases T.selected_edge_low_endpoint M hcompat i j k v u hij hjk hik huv.symm
      hAB hAC hs' hz' hzo h with h | h
    · subst u
      exact (Set.disjoint_left.mp (hW v hs)) hz hzo
    · exact hno u h
  · rcases T.selected_edge_low_endpoint M hcompat i j k u v hij hjk hik huv
      hAB hAC hs hz hzo h with h | h
    · subst v
      exact (Set.disjoint_left.mp (hW u (by rwa [closedSegment_symm]))) (by rwa [closedSegment_symm]) hzo
    · exact hno v h

/-- If a nonidentical corner chord meets the opposite side at a
noncorner point, one endpoint must have height strictly below one. -/
theorem blocking_chord_has_lower_endpoint (i j k u v : Corner (V := V))
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (huv : u ≠ v)
    (hne : closedSegment (T.corner j) (T.corner k) ≠ closedSegment (T.corner u) (T.corner v))
    {z : Point} (hz : z ∈ closedSegment (T.corner j) (T.corner k))
    (hz' : z ∈ closedSegment (T.corner u) (T.corner v))
    (hn : z ∉ Set.range T.corner) :
    triangleHeight (T.corner i) (T.corner j) (T.corner k)
      (T.triples_generic i j k hij hjk hik) (T.corner u) < 1 ∨
    triangleHeight (T.corner i) (T.corner j) (T.corner k)
      (T.triples_generic i j k hij hjk hik) (T.corner v) < 1 := by
  let hd := T.triples_generic i j k hij hjk hik
  let H := triangleHeight (T.corner i) (T.corner j) (T.corner k) hd
  have hheight : H z = 1 := triangleHeight_eq_one_of_mem_opposite hd hz
  have hcorner (q : Corner (V := V)) (hq : H (T.corner q) = 1) : q = j ∨ q = k := by
    by_contra! h
    have hgen := T.triples_generic j k q hjk h.2.symm h.1.symm
    have hsum := (triangleDet_chart_coordinates (T.corner i) (T.corner j) (T.corner k) (T.corner q) hd).2.2
    have hsum0 : 1-(triangleChart (T.corner i) (T.corner j) (T.corner k) hd (T.corner q)).1-
        (triangleChart (T.corner i) (T.corner j) (T.corner k) hd (T.corner q)).2 = 0 := by
      dsimp [H,triangleHeight] at hq
      linarith
    rw [hsum] at hsum0
    exact hgen ((div_eq_zero_iff.mp hsum0).resolve_right hd)
  obtain ⟨t,ht,he⟩ := hz'
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    intro h
    rw [← h,segmentPoint_zero] at he
    exact hn ⟨u,he⟩)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
    intro h
    rw [h,segmentPoint_one] at he
    exact hn ⟨v,he⟩)
  rw [← he,show H (segmentPoint (T.corner u) (T.corner v) t) =
    (1-t)*H (T.corner u)+t*H (T.corner v) from triangleHeight_affine _ _ _ _ _ _ _] at hheight
  by_contra! h
  change 1 ≤ H (T.corner u) ∧ 1 ≤ H (T.corner v) at h
  have hu : H (T.corner u) = 1 := by
    by_contra hne
    have hgt := lt_of_le_of_ne h.1 (Ne.symm hne)
    have h1 := mul_lt_mul_of_pos_left hgt (sub_pos.mpr ht1)
    have h2 := mul_le_mul_of_nonneg_left h.2 ht0.le
    nlinarith
  have hv : H (T.corner v) = 1 := by
    by_contra hne
    have hgt := lt_of_le_of_ne h.2 (Ne.symm hne)
    have h1 := mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr ht1.le)
    have h2 := mul_lt_mul_of_pos_left hgt ht0
    nlinarith
  rcases hcorner u hu with hu | hu <;> rcases hcorner v hv with hv | hv
  · exact huv (hu.trans hv.symm)
  · exact hne (by rw [hu,hv])
  · exact hne (by rw [hu,hv,closedSegment_symm])
  · exact huv (hu.trans hv.symm)

/-- Every empty selected angular wedge of width less than pi closes
to a triangle with all three sides selected and no selected segment
in its open interior. This is the local face criterion. -/
theorem empty_selected_wedge_triangle (M : Set (Set Point))
    (hsub : M ⊆ T.candidateSegments)
    (hcompat : M.Pairwise T.sideCompatibility)
    (hsat : ∀ i j : Corner (V := V), i ≠ j →
      (∀ s ∈ M, closedSegment (T.corner i) (T.corner j) ≠ s →
        T.sideCompatibility (closedSegment (T.corner i) (T.corner j)) s) →
      closedSegment (T.corner i) (T.corner j) ∈ M)
    (i j k : Corner (V := V))
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hAB : closedSegment (T.corner i) (T.corner j) ∈ M)
    (hAC : closedSegment (T.corner i) (T.corner k) ∈ M)
    (hW : ∀ l : Corner (V := V), closedSegment (T.corner i) (T.corner l) ∈ M →
      Disjoint (closedSegment (T.corner i) (T.corner l))
        (openTriangle (T.corner i) (T.corner j) (T.corner k))) :
    closedSegment (T.corner j) (T.corner k) ∈ M ∧
      ∀ s ∈ M, Disjoint s (openTriangle (T.corner i) (T.corner j) (T.corner k)) := by
  have hno := T.selected_segments_avoid_empty_wedge M hsub hcompat hsat i j k hij hjk hik hAB hAC hW
  refine ⟨hsat j k hjk ?_,hno⟩
  intro s hs hne z hz
  by_contra hn
  obtain ⟨⟨u,v,huv,rfl⟩,_⟩ := hsub hs
  have hB : z ≠ T.corner j := fun h => hn ⟨j,h.symm⟩
  have hC : z ≠ T.corner k := fun h => hn ⟨k,h.symm⟩
  rcases T.blocking_chord_has_lower_endpoint i j k u v hij hjk hik huv hne hz.1 hz.2 hn with h | h
  · obtain ⟨t,ht,hto⟩ := exists_enter_triangle_toward_lower (T.triples_generic i j k hij hjk hik) hz.1 hB hC h
    exact (Set.disjoint_left.mp (hno _ hs))
      (segmentPoint_mem_closedSegment_of_mem hz.2 (closedSegment_left _ _) t (Set.Ioo_subset_Icc_self ht)) hto
  · obtain ⟨t,ht,hto⟩ := exists_enter_triangle_toward_lower (T.triples_generic i j k hij hjk hik) hz.1 hB hC h
    exact (Set.disjoint_left.mp (hno _ hs))
      (segmentPoint_mem_closedSegment_of_mem hz.2 (closedSegment_right _ _) t (Set.Ioo_subset_Icc_self ht)) hto

end GenericTriangleSystem
end PSS.Topology

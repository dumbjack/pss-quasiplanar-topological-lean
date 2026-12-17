module

public import PSS.Topology.MeshGlobalSaturation

@[expose] public section

noncomputable section
namespace PSS.Topology

/-- Affine height relative to the two sides issuing from A. -/
def triangleHeight (A B C : Point) (hd : triangleDet A B C ≠ 0) (z : Point) : ℝ :=
  (triangleChart A B C hd z).1 + (triangleChart A B C hd z).2

theorem triangleHeight_affine (A B C P Q : Point) (hd : triangleDet A B C ≠ 0) (t : ℝ) :
    triangleHeight A B C hd (segmentPoint P Q t) =
      (1-t)*triangleHeight A B C hd P + t*triangleHeight A B C hd Q := by
  unfold triangleHeight
  rw [triangleChart_segmentPoint]
  simp only [segmentPoint]
  ring

theorem triangleHeight_lt_one_of_mem_open {A B C z : Point}
    (hd : triangleDet A B C ≠ 0) (hz : z ∈ openTriangle A B C) :
    triangleHeight A B C hd z < 1 :=
  ((mem_openTriangle_iff_chart A B C z hd).mp hz).2.2

theorem triangleHeight_eq_one_of_mem_opposite {A B C z : Point}
    (hd : triangleDet A B C ≠ 0) (hz : z ∈ closedSegment B C) :
    triangleHeight A B C hd z = 1 := by
  obtain ⟨t,ht,rfl⟩ := hz
  rw [triangleHeight_affine]
  simp [triangleHeight]

theorem triangleHeight_nonneg_of_mem_closed {A B C z : Point}
    (hd : triangleDet A B C ≠ 0) (hz : z ∈ closedTriangle A B C hd) :
    0 ≤ triangleHeight A B C hd z :=
  add_nonneg hz.1 hz.2.1

theorem exists_lower_endpoint {A B C P Q z : Point}
    (hd : triangleDet A B C ≠ 0) (hz : z ∈ closedSegment P Q) :
    triangleHeight A B C hd P ≤ triangleHeight A B C hd z ∨
      triangleHeight A B C hd Q ≤ triangleHeight A B C hd z := by
  obtain ⟨t,ht,rfl⟩ := hz
  rw [triangleHeight_affine]
  by_contra! h
  have h₁ := mul_le_mul_of_nonneg_left h.1.le (sub_nonneg.mpr ht.2)
  have h₂ := mul_le_mul_of_nonneg_left h.2.le ht.1
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0] at h
    linarith [h.1]
  have h₂' := mul_lt_mul_of_pos_left h.2 h0
  nlinarith

theorem segmentPoint_mem_closedSegment_of_mem {P Q x y : Point}
    (hx : x ∈ closedSegment P Q) (hy : y ∈ closedSegment P Q) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    segmentPoint x y t ∈ closedSegment P Q := by
  rw [closedSegment_eq_segment] at hx hy ⊢
  apply (convex_segment (𝕜 := ℝ) P Q).segment_subset hx hy
  rw [← closedSegment_eq_segment]
  exact ⟨t,ht,rfl⟩

theorem segmentPoint_mem_openTriangle_from_A {A B C z : Point}
    (hd : triangleDet A B C ≠ 0) (hz : z ∈ openTriangle A B C)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    segmentPoint A z t ∈ openTriangle A B C := by
  apply (mem_openTriangle_iff_chart A B C _ hd).mpr
  rw [triangleChart_segmentPoint,triangleChart_A]
  obtain ⟨hx,hy,hs⟩ := (mem_openTriangle_iff_chart A B C z hd).mp hz
  simp only [segmentPoint,mul_zero,zero_add]
  refine ⟨mul_pos ht hx,mul_pos ht hy,?_⟩
  have h := mul_lt_mul_of_pos_left hs ht
  nlinarith

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

abbrev Corner := Option V × Fin 3

/-- A corner strictly below the opposite side of a closed triangle is
either its distinguished vertex or an interior corner. -/
theorem low_corner_in_closed_triangle (i j k l : Corner (V := V))
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hl : T.corner l ∈ closedTriangle (T.corner i) (T.corner j) (T.corner k)
      (T.triples_generic i j k hij hjk hik))
    (hh : triangleHeight (T.corner i) (T.corner j) (T.corner k)
      (T.triples_generic i j k hij hjk hik) (T.corner l) < 1) :
    l = i ∨ T.corner l ∈ openTriangle (T.corner i) (T.corner j) (T.corner k) := by
  by_cases ho : T.corner l ∈ openTriangle (T.corner i) (T.corner j) (T.corner k)
  · exact Or.inr ho
  have hb : T.corner l ∈ closedSegment (T.corner i) (T.corner j) ∪
      closedSegment (T.corner j) (T.corner k) ∪ closedSegment (T.corner k) (T.corner i) :=
    (closedTriangle_diff_openTriangle _ _ _ (T.triples_generic i j k hij hjk hik)) ▸ ⟨hl,ho⟩
  rcases hb with (h | h) | h
  · rcases (T.corner_mem_segment_iff i j l hij).mp h with he | he
    · exact Or.inl he
    · subst l
      simp [triangleHeight] at hh
  · exact False.elim ((ne_of_lt hh) (triangleHeight_eq_one_of_mem_opposite _ h))
  · rcases (T.corner_mem_segment_iff k i l hik.symm).mp h with he | he
    · subst l
      simp [triangleHeight] at hh
    · exact Or.inl he

/-- A selected segment with an interior hit in a triangle whose two
sides from i are selected has a low endpoint in the closed triangle.
An endpoint outside would force a forbidden noncorner side crossing. -/
theorem selected_edge_low_endpoint (M : Set (Set Point))
    (hcompat : M.Pairwise T.sideCompatibility)
    (i j k u v : Corner (V := V))
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (huv : u ≠ v)
    (hAB : closedSegment (T.corner i) (T.corner j) ∈ M)
    (hAC : closedSegment (T.corner i) (T.corner k) ∈ M)
    (hUV : closedSegment (T.corner u) (T.corner v) ∈ M)
    {z : Point}
    (hz : z ∈ closedSegment (T.corner u) (T.corner v))
    (ho : z ∈ openTriangle (T.corner i) (T.corner j) (T.corner k))
    (hv : triangleHeight (T.corner i) (T.corner j) (T.corner k)
      (T.triples_generic i j k hij hjk hik) (T.corner v) ≤
      triangleHeight (T.corner i) (T.corner j) (T.corner k)
        (T.triples_generic i j k hij hjk hik) z) :
    v = i ∨ T.corner v ∈ openTriangle (T.corner i) (T.corner j) (T.corner k) := by
  let A := T.corner i
  let B := T.corner j
  let K := T.corner k
  let P := T.corner u
  let Q := T.corner v
  have hd := T.triples_generic i j k hij hjk hik
  let H := triangleHeight A B K hd
  have hzH : H z < 1 := triangleHeight_lt_one_of_mem_open hd ho
  have hvH : H Q ≤ H z := hv
  by_cases hcl : Q ∈ closedTriangle A B K hd
  · exact T.low_corner_in_closed_triangle i j k v hij hjk hik hcl (hvH.trans_lt hzH)
  obtain ⟨t,ht,hb,_,_⟩ := segment_unique_triangle_exit A B K z Q hd ho hcl
  let w := segmentPoint z Q t
  have hw : w ∈ closedSegment P Q :=
    segmentPoint_mem_closedSegment_of_mem hz (closedSegment_right _ _) t (Set.Ioo_subset_Icc_self ht)
  have hwH : H w < 1 := by
    change H (segmentPoint z Q t) < 1
    dsimp [H]
    rw [triangleHeight_affine]
    have h1 := mul_le_mul_of_nonneg_left hvH ht.1.le
    change (1-t)*H z+t*H Q < 1
    nlinarith
  have hwQ : w ≠ Q := by
    intro he
    have hne : z ≠ Q := fun h => hcl (h ▸ openTriangle_subset_closedTriangle A B K hd ho)
    have he' := segmentPoint_injective z Q hne (he.trans (segmentPoint_one _ _).symm)
    exact ht.2.ne he'
  have hwP : w ≠ P := by
    obtain ⟨s,hs,he⟩ := hz
    have hw' : w = segmentPoint P Q ((1-t)*s+t) := by
      dsimp [w]
      rw [← he]
      apply Prod.ext <;> simp [segmentPoint] <;> ring
    intro he'
    have hne : P ≠ Q := fun h => huv (T.corner_injective h)
    have he'' := segmentPoint_injective P Q hne (hw'.symm.trans (he'.trans (segmentPoint_zero _ _).symm))
    have hpos := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) hs.1) ht.1
    linarith
  have hwn := T.interior_segment_notMem_corners u v huv hw hwP hwQ
  have hbd : w ∈ closedSegment A B ∪ closedSegment B K ∪ closedSegment K A :=
    (closedTriangle_diff_openTriangle A B K hd) ▸ hb
  have hnotAB : closedSegment P Q ≠ closedSegment A B := by
    intro he
    have hzz : z ∈ closedSegment A B := he ▸ hz
    have hbd' : z ∈ closedTriangle A B K hd \ openTriangle A B K :=
      (closedTriangle_diff_openTriangle A B K hd).symm ▸ Or.inl (Or.inl hzz)
    exact hbd'.2 ho
  have hnotAC : closedSegment P Q ≠ closedSegment A K := by
    intro he
    have hzz : z ∈ closedSegment K A := (closedSegment_symm A K) ▸ (he ▸ hz)
    have hbd' : z ∈ closedTriangle A B K hd \ openTriangle A B K :=
      (closedTriangle_diff_openTriangle A B K hd).symm ▸ Or.inr hzz
    exact hbd'.2 ho
  rcases hbd with (hh | hh) | hh
  · exact False.elim (hwn (hcompat hUV hAB hnotAB ⟨hw,hh⟩))
  · exact False.elim (hwH.ne (triangleHeight_eq_one_of_mem_opposite hd hh))
  · exact False.elim (hwn (hcompat hUV hAC hnotAC ⟨hw,(closedSegment_symm K A) ▸ hh⟩))


/-- A blocker incident to the distinguished corner cannot meet a
different chord from that corner away from a corner. -/
theorem same_origin_chord_eq_of_noncorner_meet (i l u : Corner (V := V))
    (hil : i ≠ l) (hiu : i ≠ u) {z : Point}
    (hz : z ∈ closedSegment (T.corner i) (T.corner l))
    (hu : z ∈ closedSegment (T.corner i) (T.corner u))
    (hn : z ∉ Set.range T.corner) :
    closedSegment (T.corner i) (T.corner l) = closedSegment (T.corner i) (T.corner u) := by
  by_cases h : l = u
  · rw [h]
  · exact False.elim (hn ⟨i,(shared_endpoint_segment_meet
      (T.triples_generic i l u hil h hiu) hz hu).symm⟩)

/-- A minimal-height interior corner is visible from i, so its chord
must already be selected by global saturation. -/
theorem minimal_interior_corner_visible (M : Set (Set Point))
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
    (l : Corner (V := V))
    (hl : T.corner l ∈ openTriangle (T.corner i) (T.corner j) (T.corner k))
    (hmin : ∀ q : Corner (V := V),
      T.corner q ∈ openTriangle (T.corner i) (T.corner j) (T.corner k) →
      triangleHeight (T.corner i) (T.corner j) (T.corner k)
        (T.triples_generic i j k hij hjk hik) (T.corner l) ≤
      triangleHeight (T.corner i) (T.corner j) (T.corner k)
        (T.triples_generic i j k hij hjk hik) (T.corner q)) :
    closedSegment (T.corner i) (T.corner l) ∈ M := by
  let hd := T.triples_generic i j k hij hjk hik
  let H := triangleHeight (T.corner i) (T.corner j) (T.corner k) hd
  have hlH : 0 < H (T.corner l) := by
    obtain ⟨hx,hy,_⟩ := (mem_openTriangle_iff_chart _ _ _ _ hd).mp hl
    exact add_pos hx hy
  have hiH : H (T.corner i) = 0 := by simp [H,triangleHeight]
  have hil : i ≠ l := by
    intro h
    rw [← h,hiH] at hlH
    exact (lt_irrefl _) hlH
  apply hsat i l hil
  intro s hs hne z hz
  by_contra hzn
  obtain ⟨⟨u,v,huv,rfl⟩,_⟩ := hsub hs
  obtain ⟨t,ht,he⟩ := hz.1
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    intro hh
    rw [← hh,segmentPoint_zero] at he
    exact hzn ⟨i,he⟩)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
    intro hh
    rw [hh,segmentPoint_one] at he
    exact hzn ⟨l,he⟩)
  have hzo : z ∈ openTriangle (T.corner i) (T.corner j) (T.corner k) :=
    he ▸ segmentPoint_mem_openTriangle_from_A hd hl ht0 ht1.le
  have hzH : H z < H (T.corner l) := by
    rw [← he]
    dsimp [H]
    rw [triangleHeight_affine,show triangleHeight (T.corner i) (T.corner j) (T.corner k) hd (T.corner i) = 0 from hiH]
    have h := mul_lt_mul_of_pos_right ht1 hlH
    simpa using h
  have hlow := exists_lower_endpoint hd hz.2
  rcases hlow with hlow | hlow
  · have hs' : closedSegment (T.corner v) (T.corner u) ∈ M := by rwa [closedSegment_symm]
    have hz' : z ∈ closedSegment (T.corner v) (T.corner u) := by rw [closedSegment_symm]; exact hz.2
    rcases T.selected_edge_low_endpoint M hcompat i j k v u hij hjk hik huv.symm
      hAB hAC hs' hz' hzo hlow with hu | hu
    · subst u
      exact hne (T.same_origin_chord_eq_of_noncorner_meet i l v hil huv hz.1 hz.2 hzn)
    · exact (not_lt_of_ge (hmin u hu)) (hlow.trans_lt hzH)
  · rcases T.selected_edge_low_endpoint M hcompat i j k u v hij hjk hik huv
      hAB hAC hs hz.2 hzo hlow with hv | hv
    · subst v
      have hz' : z ∈ closedSegment (T.corner i) (T.corner u) := by rw [closedSegment_symm]; exact hz.2
      exact hne ((T.same_origin_chord_eq_of_noncorner_meet i l u hil huv.symm hz.1 hz' hzn).trans (closedSegment_symm _ _))
    · exact (not_lt_of_ge (hmin v hv)) (hlow.trans_lt hzH)

/-- An open triangle bounded at i by two selected rays, with no
selected chord from i into its interior, contains no mesh corner. -/
theorem no_interior_corner_of_empty_selected_wedge (M : Set (Set Point))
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
    (hW : ∀ l : Corner (V := V), T.corner l ∈ openTriangle (T.corner i) (T.corner j) (T.corner k) →
      closedSegment (T.corner i) (T.corner l) ∉ M) :
    ∀ l : Corner (V := V), T.corner l ∉ openTriangle (T.corner i) (T.corner j) (T.corner k) := by
  classical
  intro l hl
  let S : Finset (Corner (V := V)) := Finset.univ.filter
    (fun q => T.corner q ∈ openTriangle (T.corner i) (T.corner j) (T.corner k))
  let H := fun q : Corner (V := V) => triangleHeight (T.corner i) (T.corner j) (T.corner k)
    (T.triples_generic i j k hij hjk hik) (T.corner q)
  obtain ⟨q,hq,hmin⟩ := Finset.exists_min_image S H
    ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
  have hqo := (Finset.mem_filter.mp hq).2
  exact hW q hqo (T.minimal_interior_corner_visible M hsub hcompat hsat i j k hij hjk hik
    hAB hAC q hqo (fun r hr => hmin r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩)))

end GenericTriangleSystem
end PSS.Topology

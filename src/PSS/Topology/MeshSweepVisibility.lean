module

public import PSS.Topology.MeshSweepGeometry

@[expose] public section

noncomputable section
namespace PSS.Topology

theorem chart_zero_height_on_base {A X C z : Point} (hd : triangleDet A X C ≠ 0)
    (hz : z ∈ closedTriangle A X C hd) (hy : (triangleChart A X C hd z).2 = 0) :
    z ∈ closedSegment A X := by
  let φ := triangleChart A X C hd
  have h1 : (φ z).1 ≤ 1 := by
    have h := hz.2.2
    change (φ z).1+(φ z).2 ≤ 1 at h
    linarith
  refine ⟨(φ z).1,⟨hz.1,h1⟩,?_⟩
  apply φ.injective
  change triangleChart A X C hd (segmentPoint A X (φ z).1) = φ z
  rw [triangleChart_segmentPoint,triangleChart_A,triangleChart_B]
  apply Prod.ext <;> simp [segmentPoint,φ,hy]

theorem wedgeScore_eq_zero_iff_det {A X C Q z : Point} (hd : triangleDet A X C ≠ 0) :
    wedgeScore A X C Q hd z = 0 ↔ triangleDet A Q z = 0 := by
  rw [triangleChart_det_origin A X C Q z hd]
  unfold wedgeScore
  constructor
  · intro h
    have h' : (triangleChart A X C hd Q).1*(triangleChart A X C hd z).2 -
        (triangleChart A X C hd Q).2*(triangleChart A X C hd z).1 = 0 := by linarith
    rw [h',mul_zero]
  · intro h
    have h' := (mul_eq_zero.mp h).resolve_left hd
    linarith

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

/-- A blocker crossing the candidate ray has a corner strictly on the
sweep side, even when its endpoints or the sweep triangle are reversed. -/
theorem blocker_positive_score_endpoint (i q u v : Corner (V := V)) (hiq : i ≠ q)
    (huv : u ≠ v) (X Y : Point) (hd : triangleDet (T.corner i) X Y ≠ 0)
    (hne : closedSegment (T.corner i) (T.corner q) ≠ closedSegment (T.corner u) (T.corner v))
    {z : Point} (hz : z ∈ closedSegment (T.corner i) (T.corner q))
    (hz' : z ∈ closedSegment (T.corner u) (T.corner v))
    (hn : z ∉ Set.range T.corner) :
    0 < wedgeScore (T.corner i) X Y (T.corner q) hd (T.corner u) ∨
      0 < wedgeScore (T.corner i) X Y (T.corner q) hd (T.corner v) := by
  let H := wedgeScore (T.corner i) X Y (T.corner q) hd
  have hz0 : H z = 0 := wedgeScore_zero_on_ray hd hz
  have hzero (r : Corner (V := V)) (hr : H (T.corner r) = 0) : r=i ∨ r=q := by
    by_contra! h
    exact (T.triples_generic i q r hiq h.2.symm h.1.symm) ((wedgeScore_eq_zero_iff_det hd).mp hr)
  obtain ⟨s,hs,he⟩ := hz'
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 (by
    intro h
    rw [← h,segmentPoint_zero] at he
    exact hn ⟨u,he⟩)
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 (by
    intro h
    rw [h,segmentPoint_one] at he
    exact hn ⟨v,he⟩)
  rw [← he,show H (segmentPoint (T.corner u) (T.corner v) s) =
    (1-s)*H (T.corner u)+s*H (T.corner v) from wedgeScore_affine _ _ _ _ _ _ _ _] at hz0
  by_contra! h
  change H (T.corner u) ≤ 0 ∧ H (T.corner v) ≤ 0 at h
  have hu : H (T.corner u) = 0 := by
    by_contra hn
    have hneg := lt_of_le_of_ne h.1 hn
    have h1 := mul_neg_of_pos_of_neg (sub_pos.mpr hs1) hneg
    have h2 := mul_nonpos_of_nonneg_of_nonpos hs0.le h.2
    linarith
  have hv : H (T.corner v) = 0 := by
    by_contra hn
    have hneg := lt_of_le_of_ne h.2 hn
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1.le) h.1
    have h2 := mul_neg_of_pos_of_neg hs0 hneg
    linarith
  rcases hzero u hu with hu | hu <;> rcases hzero v hv with hv | hv
  · exact huv (hu.trans hv.symm)
  · exact hne (by rw [hu,hv])
  · exact hne (by rw [hu,hv,closedSegment_symm])
  · exact huv (hu.trans hv.symm)

/-- Sweep the wedge between a clear ray AX and the chosen endpoint Y
of a selected blocker passing through X. The finite maximizer of
projective slope is visible from A. -/
theorem visible_corner_in_first_hit_triangle
    (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hsat : ∀ i j : Corner (V := V), i ≠ j →
      (∀ s ∈ M, closedSegment (T.corner i) (T.corner j) ≠ s →
        T.sideCompatibility (closedSegment (T.corner i) (T.corner j)) s) →
      closedSegment (T.corner i) (T.corner j) ∈ M)
    (i c d : Corner (V := V)) (hcd : c ≠ d) (X : Point)
    (hd : triangleDet (T.corner i) X (T.corner c) ≠ 0)
    (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) (hX : X = segmentPoint (T.corner c) (T.corner d) s)
    (hXnot : X ∉ Set.range T.corner)
    (hE : closedSegment (T.corner c) (T.corner d) ∈ M)
    (hclear : ∀ z ∈ closedSegment (T.corner i) X, z ≠ T.corner i → z ≠ X → z ∉ meshCuts M) :
    ∃ q : Corner (V := V), q ≠ i ∧
      T.corner q ∈ closedTriangle (T.corner i) X (T.corner c) hd ∧
      closedSegment (T.corner i) (T.corner q) ∈ M := by
  classical
  let A := T.corner i
  let Y := T.corner c
  let B := T.corner d
  let φ := triangleChart A X Y hd
  let Δ := closedTriangle A X Y hd
  let E := closedSegment Y B
  have hBY := chart_other_endpoint_height hd s hs hX
  have hBneg : (φ B).2 < 0 := hBY.1
  have hEh (z : Point) (hz : z ∈ E) : triangleHeight A X Y hd z = 1 :=
    chart_height_constant_on_segment hd hBY.2 hz
  have hXE : X ∈ E := ⟨s,Set.Ioo_subset_Icc_self hs,hX.symm⟩
  have hYE : Y ∈ E := closedSegment_left _ _
  have hXYE : closedSegment X Y ⊆ E := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := hz
    exact segmentPoint_mem_closedSegment_of_mem hXE hYE t ht
  have hpositive (r : Corner (V := V)) (hr : T.corner r ∈ Δ) (hne : r ≠ i) :
      0 < (φ (T.corner r)).2 := by
    apply lt_of_le_of_ne hr.2.1
    intro hy
    have hm := chart_zero_height_on_base hd hr hy.symm
    have hrA : T.corner r ≠ A := fun he => hne (T.corner_injective he)
    have hrX : T.corner r ≠ X := fun he => hXnot ⟨r,he⟩
    exact hclear _ hm hrA hrX (T.corner_mem_meshCuts M hB r)
  let S : Finset (Corner (V := V)) := Finset.univ.filter fun r => r ≠ i ∧ T.corner r ∈ Δ
  let slope := fun r : Corner (V := V) => (φ (T.corner r)).1/(φ (T.corner r)).2
  have hci : c ≠ i := by
    intro he
    have h : triangleDet A X Y = 0 := by dsimp [A,Y]; rw [he,triangleDet_self_left]
    exact hd h
  have hYΔ : Y ∈ Δ := by
    change 0 ≤ (φ Y).1 ∧ 0 ≤ (φ Y).2 ∧ (φ Y).1+(φ Y).2 ≤ 1
    rw [show φ Y = (0,1) from triangleChart_C _ _ _ _]
    norm_num
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image S slope
    ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hci,hYΔ⟩⟩
  obtain ⟨hqi,hqΔ⟩ := (Finset.mem_filter.mp hq).2
  let Q := T.corner q
  let H := wedgeScore A X Y Q hd
  have hqY : 0 < (φ Q).2 := hpositive q hqΔ hqi
  refine ⟨q,hqi,hqΔ,hsat i q hqi.symm ?_⟩
  intro L hL hne z hz
  by_contra hzn
  obtain ⟨⟨u,v,huv,rfl⟩,_⟩ := hsub hL
  have hLz : z ∈ closedSegment (T.corner u) (T.corner v) := hz.2
  have hscore := T.blocker_positive_score_endpoint i q u v hqi.symm huv X Y hd hne hz.1 hz.2 hzn
  obtain ⟨t,ht,he⟩ := hz.1
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    intro h
    rw [← h,segmentPoint_zero] at he
    exact hzn ⟨i,he⟩)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
    intro h
    rw [h,segmentPoint_one] at he
    exact hzn ⟨q,he⟩)
  have hzHeight : triangleHeight A X Y hd z < 1 := by
    rw [← he,triangleHeight_affine]
    have hA0 : triangleHeight A X Y hd A = 0 := by simp [triangleHeight]
    rw [hA0,mul_zero,zero_add]
    have hh := mul_le_mul_of_nonneg_left hqΔ.2.2 ht0.le
    change t*triangleHeight A X Y hd Q ≤ t*1 at hh
    linarith
  have hLE : closedSegment (T.corner u) (T.corner v) ≠ E := by
    intro he
    exact hzHeight.ne (hEh z (he ▸ hLz))
  have hcontr (r : Corner (V := V))
      (hr : T.corner r ∈ closedSegment (T.corner u) (T.corner v))
      (hrpos : 0 < H (T.corner r)) : False := by
    let R := T.corner r
    have hRΔ : R ∈ Δ := by
      by_contra hnot
      obtain ⟨w,hw,hwo,hwpos⟩ := wedgeScore_positive_enters hd hqΔ hqY t ⟨ht0,ht1⟩ he.symm hrpos
      have hwL : w ∈ closedSegment (T.corner u) (T.corner v) := by
        obtain ⟨a,ha,rfl⟩ := hw
        exact segmentPoint_mem_closedSegment_of_mem hLz hr a ha
      obtain ⟨b,hb,hbd,_,_⟩ := segment_unique_triangle_exit A X Y w R hd hwo hnot
      let y := segmentPoint w R b
      have hyL : y ∈ closedSegment (T.corner u) (T.corner v) :=
        segmentPoint_mem_closedSegment_of_mem hwL hr b (Set.Ioo_subset_Icc_self hb)
      have hyPos : 0 < H y := by
        change 0 < H (segmentPoint w R b)
        rw [show H (segmentPoint w R b) = (1-b)*H w+b*H R from wedgeScore_affine _ _ _ _ _ _ _ _]
        exact add_pos (mul_pos (sub_pos.mpr hb.2) hwpos) (mul_pos hb.1 hrpos)
      have hyB : y ∈ closedSegment A X ∪ closedSegment X Y ∪ closedSegment Y A :=
        (closedTriangle_diff_openTriangle A X Y hd) ▸ hbd
      have hyA : y ≠ A := by
        intro he
        rw [he,show H A = 0 from wedgeScore_A _ _ _ _ _] at hyPos
        exact (lt_irrefl _) hyPos
      have hyNotY : y ≠ Y := by
        intro he
        have hh := wedgeScore_nonpos_on_far_ray hd hqΔ (show Y ∈ closedSegment Y A from closedSegment_left _ _)
        exact (not_lt_of_ge hh) (he ▸ hyPos)
      have hEcontra (hyE : y ∈ E) (hyn : y ∉ Set.range T.corner) : False :=
        hyn (hcompat hL hE hLE ⟨hyL,hyE⟩)
      rcases hyB with (h | h) | h
      · by_cases hyX : y = X
        · exact hEcontra (hyX.symm ▸ hXE) (hyX.symm ▸ hXnot)
        · exact hclear y h hyA hyX (Set.mem_iUnion.mpr ⟨⟨_,hL⟩,hyL⟩)
      · have hyE := hXYE h
        have hyn : y ∉ Set.range T.corner := by
          rintro ⟨l,he⟩
          have h' : T.corner l ∈ E := he.symm ▸ hyE
          rcases (T.corner_mem_segment_iff c d l hcd).mp h' with h' | h'
          · exact hyNotY (he.symm.trans (congrArg T.corner h'))
          · have he' : y = B := he.symm.trans (congrArg T.corner h')
            have hcl := hbd.1
            change 0 ≤ (φ y).1 ∧ 0 ≤ (φ y).2 ∧ (φ y).1+(φ y).2 ≤ 1 at hcl
            rw [he'] at hcl
            exact (not_lt_of_ge hcl.2.1) hBneg
        exact hEcontra hyE hyn
      · exact (not_lt_of_ge (wedgeScore_nonpos_on_far_ray hd hqΔ h)) hyPos
    have hri : r ≠ i := by
      intro he
      have hh : H R = 0 := by dsimp [R]; rw [he]; exact wedgeScore_A _ _ _ _ _
      rw [hh] at hrpos
      exact (lt_irrefl _) hrpos
    have hrY := hpositive r hRΔ hri
    have hlt : slope q < slope r := by
      apply (div_lt_div_iff₀ hqY hrY).mpr
      change 0 < (φ Q).2*(φ R).1-(φ Q).1*(φ R).2 at hrpos
      change (φ Q).1*(φ R).2 < (φ R).1*(φ Q).2
      linarith [hrpos,mul_comm (φ R).1 (φ Q).2]
    exact (not_lt_of_ge (hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hri,hRΔ⟩))) hlt
  rcases hscore with hu | hv
  · exact hcontr u (closedSegment_left _ _) hu
  · exact hcontr v (closedSegment_right _ _) hv

end GenericTriangleSystem
end PSS.Topology

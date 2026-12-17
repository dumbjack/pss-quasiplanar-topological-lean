module

public import PSS.Topology.SimpleChainVertexRays

@[expose] public section

noncomputable section
namespace PSS.Topology

def closedTriangle (A B C : Point) (hd : triangleDet A B C ≠ 0) : Set Point :=
  {z | 0 ≤ (triangleChart A B C hd z).1 ∧
    0 ≤ (triangleChart A B C hd z).2 ∧
    (triangleChart A B C hd z).1+(triangleChart A B C hd z).2 ≤ 1}

theorem mem_openTriangle_iff_chart (A B C z : Point) (hd : triangleDet A B C ≠ 0) :
    z ∈ openTriangle A B C ↔
      0 < (triangleChart A B C hd z).1 ∧
      0 < (triangleChart A B C hd z).2 ∧
      (triangleChart A B C hd z).1+(triangleChart A B C hd z).2 < 1 := by
  have h := triangleChart_openTriangle A B C hd
  have hiff : z ∈ openTriangle A B C ↔ triangleChart A B C hd z ∈ horizontalTriangle 0 1 0 1 := by
    constructor
    · intro hz; rw [← h]; exact ⟨z,hz,rfl⟩
    · intro hz; rw [← h] at hz
      obtain ⟨w,hw,he⟩ := hz
      exact (triangleChart A B C hd).injective he ▸ hw
  rw [hiff]
  simp only [horizontalTriangle,Set.mem_ofPred_eq,mul_zero,one_mul,sub_self,zero_mul,sub_zero,
    zero_sub,neg_mul,sub_neg_eq_add]
  tauto

theorem closedTriangle_closed (A B C : Point) (hd : triangleDet A B C ≠ 0) :
    IsClosed (closedTriangle A B C hd) := by
  let φ := triangleChart A B C hd
  have h₁ := isClosed_le (f := fun _ : Point => (0:ℝ)) (g := fun z => (φ z).1)
    continuous_const φ.continuous.fst
  have h₂ := isClosed_le (f := fun _ : Point => (0:ℝ)) (g := fun z => (φ z).2)
    continuous_const φ.continuous.snd
  have h₃ := isClosed_le (f := fun z => (φ z).1+(φ z).2) (g := fun _ : Point => (1:ℝ))
    (φ.continuous.fst.add φ.continuous.snd) continuous_const
  exact h₁.inter (h₂.inter h₃)

theorem openTriangle_open (A B C : Point) (hd : triangleDet A B C ≠ 0) :
    IsOpen (openTriangle A B C) := by
  let φ := triangleChart A B C hd
  have he : openTriangle A B C =
      {z | 0 < (φ z).1 ∧ 0 < (φ z).2 ∧ (φ z).1+(φ z).2 < 1} := by
    ext z; exact mem_openTriangle_iff_chart A B C z hd
  rw [he]
  exact (isOpen_lt (f := fun _ : Point => (0:ℝ)) (g := fun z => (φ z).1) continuous_const φ.continuous.fst).inter
    ((isOpen_lt (f := fun _ : Point => (0:ℝ)) (g := fun z => (φ z).2) continuous_const φ.continuous.snd).inter
      (isOpen_lt (f := fun z => (φ z).1+(φ z).2) (g := fun _ : Point => (1:ℝ)) (φ.continuous.fst.add φ.continuous.snd) continuous_const))

theorem openTriangle_subset_closedTriangle (A B C : Point) (hd : triangleDet A B C ≠ 0) :
    openTriangle A B C ⊆ closedTriangle A B C hd := by
  intro z hz
  obtain ⟨h₁,h₂,h₃⟩ := (mem_openTriangle_iff_chart A B C z hd).mp hz
  exact ⟨h₁.le,h₂.le,h₃.le⟩

/-- Every strict convex interpolation from an interior point to a
closed-triangle point is still in the interior, before the endpoint. -/
theorem segmentPoint_mem_openTriangle (A B C x y : Point)
    (hd : triangleDet A B C ≠ 0) (hx : x ∈ openTriangle A B C)
    (hy : y ∈ closedTriangle A B C hd) (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    segmentPoint x y t ∈ openTriangle A B C := by
  apply (mem_openTriangle_iff_chart A B C _ hd).mpr
  rw [triangleChart_segmentPoint A B C x y hd]
  let u := triangleChart A B C hd x
  let v := triangleChart A B C hd y
  obtain ⟨h₁,h₂,h₃⟩ := (mem_openTriangle_iff_chart A B C x hd).mp hx
  obtain ⟨h₄,h₅,h₆⟩ := hy
  change 0 < u.1 at h₁
  change 0 < u.2 at h₂
  change u.1+u.2 < 1 at h₃
  change 0 ≤ v.1 at h₄
  change 0 ≤ v.2 at h₅
  change v.1+v.2 ≤ 1 at h₆
  change 0 < (1-t)*u.1+t*v.1 ∧ 0 < (1-t)*u.2+t*v.2 ∧
    (1-t)*u.1+t*v.1+((1-t)*u.2+t*v.2) < 1
  have hp := sub_pos.mpr ht1
  refine ⟨add_pos_of_pos_of_nonneg (mul_pos hp h₁) (mul_nonneg ht h₄),
    add_pos_of_pos_of_nonneg (mul_pos hp h₂) (mul_nonneg ht h₅),?_⟩
  have ha := mul_lt_mul_of_pos_left h₃ hp
  have hb := mul_le_mul_of_nonneg_left h₆ ht
  nlinarith

/-- A segment from the interior to the outside of a closed triangle
has precisely one boundary parameter, with strict interior before it
and strict exterior after it. -/
theorem segment_unique_triangle_exit (A B C x y : Point)
    (hd : triangleDet A B C ≠ 0) (hx : x ∈ openTriangle A B C)
    (hy : y ∉ closedTriangle A B C hd) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1,
      segmentPoint x y t ∈ closedTriangle A B C hd \ openTriangle A B C ∧
      (∀ s ∈ Set.Ico 0 t, segmentPoint x y s ∈ openTriangle A B C) ∧
      (∀ s ∈ Set.Ioc t 1, segmentPoint x y s ∉ closedTriangle A B C hd) := by
  let f := segmentPoint x y
  let K := Set.Icc (0:ℝ) 1 ∩ f ⁻¹' closedTriangle A B C hd
  have hf : Continuous f := by dsimp [f]; unfold segmentPoint; fun_prop
  have hK : IsCompact K := isCompact_Icc.inter_right ((closedTriangle_closed A B C hd).preimage hf)
  have h0 : f 0 ∈ openTriangle A B C := by rw [show f 0 = x from segmentPoint_zero x y]; exact hx
  obtain ⟨t,ht,hmax⟩ := hK.exists_isMaxOn
    ⟨0,by norm_num,openTriangle_subset_closedTriangle A B C hd h0⟩ continuous_id.continuousOn
  have ht1 : t < 1 := lt_of_le_of_ne ht.1.2 (by
    intro he
    have hh := ht.2
    change f t ∈ closedTriangle A B C hd at hh
    rw [he,show f 1 = y from segmentPoint_one x y] at hh
    exact hy hh)
  have hOpen : IsOpen (f ⁻¹' openTriangle A B C) := (openTriangle_open A B C hd).preimage hf
  have habove (s : ℝ) (hs : 0 ≤ s) (hs1 : s < 1) (hm : f s ∈ openTriangle A B C) :
      ∃ u ∈ K, s < u := by
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hOpen s hm
    let d := min ε (1-s)/2
    have hmin : 0 < min ε (1-s) := lt_min hε (sub_pos.mpr hs1)
    have hp : 0 < d := by dsimp [d]; linarith
    have hde : d < ε := by
      have hh := min_le_left ε (1-s)
      dsimp [d] at hp ⊢; linarith
    have hd1 : d < 1-s := by
      have hh := min_le_right ε (1-s)
      dsimp [d] at hp ⊢; linarith
    refine ⟨s+d,⟨⟨by linarith,by linarith⟩,openTriangle_subset_closedTriangle A B C hd (hball ?_)⟩,by linarith⟩
    rw [Metric.mem_ball,Real.dist_eq,show s+d-s=d by ring,abs_of_pos hp]
    exact hde
  obtain ⟨u,hu,hu0⟩ := habove 0 le_rfl (by norm_num) h0
  have ht0 : 0 < t := hu0.trans_le (hmax hu)
  have htn : f t ∉ openTriangle A B C := by
    intro hm
    obtain ⟨u,hu,huT⟩ := habove t ht0.le ht1 hm
    exact (not_lt_of_ge (hmax hu)) huT
  refine ⟨t,⟨ht0,ht1⟩,⟨ht.2,htn⟩,?_ ,?_⟩
  · intro s hs
    have hq : 0 ≤ s/t := div_nonneg hs.1 ht0.le
    have hq1 : s/t < 1 := (div_lt_iff₀ ht0).mpr (by simpa using hs.2)
    have hh := segmentPoint_mem_openTriangle A B C x (f t) hd hx ht.2 (s/t) hq hq1
    have he : segmentPoint x (f t) (s/t) = f s := by
      apply Prod.ext <;> dsimp [f,segmentPoint] <;> field_simp [ht0.ne'] <;> ring
    change f s ∈ openTriangle A B C
    rw [← he]; exact hh
  · intro s hs hm
    exact (not_lt_of_ge (hmax (show s ∈ K from ⟨⟨ht0.le.trans hs.1.le,hs.2⟩,hm⟩))) hs.1


/-- The boundary layer is exactly the union of the three actual sides. -/
theorem closedTriangle_diff_openTriangle (A B C : Point) (hd : triangleDet A B C ≠ 0) :
    closedTriangle A B C hd \ openTriangle A B C =
      closedSegment A B ∪ closedSegment B C ∪ closedSegment C A := by
  let φ := triangleChart A B C hd
  have hAB := triangleChart_base A B C hd
  have hBC : φ '' closedSegment B C = closedSegment (1,0) (0,1) := by
    change triangleChart A B C hd '' closedSegment B C = _
    rw [triangleChart_closedSegment,triangleChart_B,triangleChart_C]
  have hCA : φ '' closedSegment C A = closedSegment (0,1) (0,0) := by
    change triangleChart A B C hd '' closedSegment C A = _
    rw [triangleChart_closedSegment,triangleChart_C,triangleChart_A]
  have hb (z : Point) : z ∈ closedTriangle A B C hd \ openTriangle A B C ↔
      0 ≤ (φ z).1 ∧ 0 ≤ (φ z).2 ∧ (φ z).1+(φ z).2 ≤ 1 ∧
      ((φ z).1 = 0 ∨ (φ z).2 = 0 ∨ (φ z).1+(φ z).2 = 1) := by
    rw [Set.mem_diff,mem_openTriangle_iff_chart A B C z hd]
    change (0 ≤ (φ z).1 ∧ 0 ≤ (φ z).2 ∧ (φ z).1+(φ z).2 ≤ 1) ∧
      ¬ (0 < (φ z).1 ∧ 0 < (φ z).2 ∧ (φ z).1+(φ z).2 < 1) ↔ _
    constructor
    · rintro ⟨⟨hx,hy,hs⟩,hn⟩
      refine ⟨hx,hy,hs,?_⟩
      by_contra! hh
      exact hn ⟨lt_of_le_of_ne hx hh.1.symm,lt_of_le_of_ne hy hh.2.1.symm,
        lt_of_le_of_ne hs hh.2.2⟩
    · rintro ⟨hx,hy,hs,he⟩
      refine ⟨⟨hx,hy,hs⟩,?_⟩
      rintro ⟨hx',hy',hs'⟩
      rcases he with h | h | h <;> linarith
  ext z
  rw [hb]
  have hABiff : z ∈ closedSegment A B ↔ (φ z).1 ∈ Set.Icc (0:ℝ) 1 ∧ (φ z).2 = 0 := by
    have h : z ∈ closedSegment A B ↔ φ z ∈ φ '' closedSegment A B := by
      constructor
      · intro hz; exact ⟨z,hz,rfl⟩
      · rintro ⟨q,hq,he⟩; exact φ.injective he ▸ hq
    rw [h,show φ '' closedSegment A B = horizontalBase 0 1 from hAB]
    simp [horizontalBase]
  have hBCiff : z ∈ closedSegment B C ↔ 0 ≤ (φ z).1 ∧ 0 ≤ (φ z).2 ∧ (φ z).1+(φ z).2 = 1 := by
    constructor
    · intro hz
      have hm : φ z ∈ closedSegment (1,0) (0,1) := hBC ▸ ⟨z,hz,rfl⟩
      obtain ⟨t,ht,he⟩ := hm
      rw [← he]
      simp only [segmentPoint,mul_one,mul_zero,add_zero,zero_add]
      exact ⟨by linarith [ht.2],ht.1,by ring⟩
    · rintro ⟨hx,hy,hs⟩
      have hm : φ z ∈ closedSegment (1,0) (0,1) := by
        refine ⟨(φ z).2,⟨hy,by linarith⟩,?_⟩
        apply Prod.ext <;> simp [segmentPoint] <;> linarith
      rw [← hBC] at hm
      obtain ⟨w,hw,he⟩ := hm
      exact φ.injective he ▸ hw
  have hCAiff : z ∈ closedSegment C A ↔ (φ z).2 ∈ Set.Icc (0:ℝ) 1 ∧ (φ z).1 = 0 := by
    constructor
    · intro hz
      have hm : φ z ∈ closedSegment (0,1) (0,0) := hCA ▸ ⟨z,hz,rfl⟩
      obtain ⟨t,ht,he⟩ := hm
      rw [← he]
      simp only [segmentPoint,mul_one,mul_zero,add_zero,zero_add]
      exact ⟨⟨by linarith [ht.2],by linarith [ht.1]⟩,trivial⟩
    · rintro ⟨hy,hx⟩
      have hm : φ z ∈ closedSegment (0,1) (0,0) := by
        refine ⟨1-(φ z).2,⟨by linarith [hy.2],by linarith [hy.1]⟩,?_⟩
        apply Prod.ext <;> simp [segmentPoint,hx]
      rw [← hCA] at hm
      obtain ⟨w,hw,he⟩ := hm
      exact φ.injective he ▸ hw
  simp only [Set.mem_union,hABiff,hBCiff,hCAiff]
  constructor
  · rintro ⟨hx,hy,hs,h⟩
    rcases h with h | h | h
    · exact Or.inr ⟨⟨hy,by linarith⟩,h⟩
    · exact Or.inl (Or.inl ⟨⟨hx,by linarith⟩,h⟩)
    · exact Or.inl (Or.inr ⟨hx,hy,h⟩)
  · rintro ((h | h) | h)
    · exact ⟨h.1.1,by linarith [h.2],by linarith [h.1.2,h.2],Or.inr (Or.inl h.2)⟩
    · exact ⟨h.1,h.2.1,h.2.2.le,Or.inr (Or.inr h.2.2)⟩
    · exact ⟨by linarith [h.2],h.1.1,by linarith [h.1.2,h.2],Or.inl h.2⟩

theorem segment_triangle_boundary_unique (A B C x y : Point)
    (hd : triangleDet A B C ≠ 0) (hx : x ∈ openTriangle A B C)
    (hy : y ∉ closedTriangle A B C hd) :
    ∃! z, z ∈ closedSegment x y ∧
      z ∈ closedSegment A B ∪ closedSegment B C ∪ closedSegment C A := by
  obtain ⟨t,ht,hb,hi,ho⟩ := segment_unique_triangle_exit A B C x y hd hx hy
  refine ⟨segmentPoint x y t,⟨⟨t,Set.Ioo_subset_Icc_self ht,rfl⟩,
    (closedTriangle_diff_openTriangle A B C hd) ▸ hb⟩,?_⟩
  rintro z ⟨⟨s,hs,rfl⟩,hz⟩
  rw [← closedTriangle_diff_openTriangle A B C hd] at hz
  rcases lt_trichotomy s t with h | h | h
  · exact False.elim (hz.2 (hi s ⟨hs.1,h⟩))
  · rw [h]
  · exact False.elim (ho s ⟨h,hs.2⟩ hz.1)

end PSS.Topology

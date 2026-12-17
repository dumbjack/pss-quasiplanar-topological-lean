module

public import PSS.Topology.TriangleWedgeCrossing

@[expose] public section

set_option maxHeartbeats 600000

noncomputable section
namespace PSS.Topology

open unitInterval

/-- Clamp a real number into `I = [0, 1]`. -/
private def clampI (x : ℝ) : I :=
  ⟨max 0 (min 1 x), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

private theorem clampI_continuous : Continuous clampI :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private theorem clampI_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (clampI x : ℝ) = x := by
  simp [clampI, min_eq_right hx.2, max_eq_right hx.1]

/-- Concatenate two continuous paths on `I = [0, 1]` meeting at `p 1 = q 0`,
using `clampI` so continuity follows directly from `Continuous.if_le`. -/
private def pathAppend (p q : C(I, ℂ)) (h : p 1 = q 0) : C(I, ℂ) where
  toFun s :=
    if (s : ℝ) ≤ 1 / 2 then p (clampI (2 * (s : ℝ)))
    else q (clampI (2 * (s : ℝ) - 1))
  continuous_toFun := by
    apply Continuous.if_le
    · exact p.continuous.comp (clampI_continuous.comp (by fun_prop))
    · exact q.continuous.comp (clampI_continuous.comp (by fun_prop))
    · exact continuous_subtype_val
    · exact continuous_const
    · intro s hs
      have h1 : clampI (2 * (s : ℝ)) = 1 :=
        Subtype.ext (by rw [clampI_of_mem ⟨by linarith, by linarith⟩]; show 2 * (s : ℝ) = (1 : ℝ); linarith)
      have h2 : clampI (2 * (s : ℝ) - 1) = 0 :=
        Subtype.ext (by rw [clampI_of_mem ⟨by linarith, by linarith⟩]; show 2 * (s : ℝ) - 1 = (0 : ℝ); linarith)
      rw [h1, h2, h]

private theorem pathAppend_zero (p q : C(I, ℂ)) (h : p 1 = q 0) :
    pathAppend p q h 0 = p 0 := by
  have h0 : clampI 0 = 0 := Subtype.ext (by simp [clampI])
  simp [pathAppend, h0]

private theorem pathAppend_one (p q : C(I, ℂ)) (h : p 1 = q 0) :
    pathAppend p q h 1 = q 1 := by
  have h1 : clampI (2 - 1) = 1 := Subtype.ext (by simp [clampI]; norm_num)
  have hle : ¬ ((1 : ℝ) ≤ 2⁻¹) := by norm_num
  simp [pathAppend, hle, h1]

private theorem pathAppend_mem {p q : C(I, ℂ)} {h : p 1 = q 0} (s : I) :
    (∃ u : I, pathAppend p q h s = p u) ∨ (∃ v : I, pathAppend p q h s = q v) := by
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · left; exact ⟨clampI (2 * (s : ℝ)), by simp only [pathAppend, ContinuousMap.coe_mk, ite_eq_left hs]⟩
  · right; exact ⟨clampI (2 * (s : ℝ) - 1), by simp only [pathAppend, ContinuousMap.coe_mk, ite_eq_right hs]⟩

/-- Affine triangle chart as a complex point `x + i * y`. -/
private def triangleChartC (A B C : Point) (hd : triangleDet A B C ≠ 0) (z : Point) : ℂ :=
  let q := triangleChart A B C hd z
  (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

private theorem triangleChartC_continuous (A B C : Point) (hd : triangleDet A B C ≠ 0) :
    Continuous (triangleChartC A B C hd) := by
  unfold triangleChartC
  fun_prop

private theorem triangleChartC_re (A B C : Point) (hd : triangleDet A B C ≠ 0) (z : Point) :
    (triangleChartC A B C hd z).re = (triangleChart A B C hd z).1 := by
  simp [triangleChartC]

private theorem triangleChartC_im (A B C : Point) (hd : triangleDet A B C ≠ 0) (z : Point) :
    (triangleChartC A B C hd z).im = (triangleChart A B C hd z).2 := by
  simp [triangleChartC]

private theorem triangleChartC_injective (A B C : Point) (hd : triangleDet A B C ≠ 0) :
    Function.Injective (triangleChartC A B C hd) := by
  intro x y h
  apply (triangleChart A B C hd).injective
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [triangleChartC_re, triangleChartC_re] at hre
  rw [triangleChartC_im, triangleChartC_im] at him
  exact Prod.ext hre him

private theorem triangleChart_sideBC (A B C : Point) (hd : triangleDet A B C ≠ 0)
    {z : Point} (hz : z ∈ closedSegment B C) :
    (triangleChart A B C hd z).1 + (triangleChart A B C hd z).2 = 1 ∧
      0 ≤ (triangleChart A B C hd z).1 ∧ 0 ≤ (triangleChart A B C hd z).2 := by
  rcases hz with ⟨t, ht, rfl⟩
  rw [triangleChart_segmentPoint, triangleChart_B, triangleChart_C]
  simp only [segmentPoint]
  exact ⟨by ring, by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩

private theorem triangleChart_sideBC_strict (A B C : Point) (hd : triangleDet A B C ≠ 0)
    {z : Point} (hz : z ∈ closedSegment B C) (hB : z ≠ B) (hC : z ≠ C) :
    0 < (triangleChart A B C hd z).1 ∧ 0 < (triangleChart A B C hd z).2 := by
  rcases hz with ⟨t, ht, rfl⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    intro h; apply hB; subst t; simp [segmentPoint])
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
    intro h; apply hC; subst t; simp [segmentPoint])
  rw [triangleChart_segmentPoint, triangleChart_B, triangleChart_C]
  simp only [segmentPoint]
  exact ⟨by linarith, by linarith⟩

/-- L-shaped escape ray in the upper half-plane from `(x₀, y₀)` horizontally
to `(x₁, y₀)` and then vertically down to `(x₁, 0)`. -/
private def lRay (x₀ y₀ x₁ : ℝ) : C(I, ℂ) :=
  pathAppend
    ⟨fun s => ((x₀ + (x₁ - x₀) * (s : ℝ) : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I, by fun_prop⟩
    ⟨fun s => (x₁ : ℂ) + ((y₀ * (1 - (s : ℝ)) : ℝ) : ℂ) * Complex.I, by fun_prop⟩
    (by simp)

private theorem lRay_zero (x₀ y₀ x₁ : ℝ) :
    lRay x₀ y₀ x₁ 0 = (x₀ : ℂ) + (y₀ : ℂ) * Complex.I := by
  rw [lRay, pathAppend_zero]; simp

private theorem lRay_one (x₀ y₀ x₁ : ℝ) :
    lRay x₀ y₀ x₁ 1 = (x₁ : ℂ) := by
  rw [lRay, pathAppend_one]; simp

private theorem lRay_im_nonneg {x₀ y₀ x₁ : ℝ} (hy : 0 ≤ y₀) (s : I) :
    0 ≤ (lRay x₀ y₀ x₁ s).im := by
  rcases pathAppend_mem s with ⟨u, hu⟩ | ⟨v, hv⟩
  · rw [lRay, hu]; simp [hy]
  · rw [lRay, hv]; simp; exact mul_nonneg hy (sub_nonneg.mpr v.property.2)

private theorem lRay_im_le {x₀ y₀ x₁ : ℝ} (hy : 0 ≤ y₀) (s : I) :
    (lRay x₀ y₀ x₁ s).im ≤ y₀ := by
  rcases pathAppend_mem s with ⟨u, hu⟩ | ⟨v, hv⟩
  · rw [lRay, hu]; simp
  · rw [lRay, hv]; simp; nlinarith [v.property.1]

/-- Escape ray to the left from `(0, y)` to `(-1, 0)`.
Every point on the ray except its start has `re < 0`. -/
private theorem lRay_left_re_neg {y : ℝ} (s : I) (hs : s ≠ 0) :
    (lRay 0 y (-1) s).re < 0 := by
  by_cases hhalf : (s : ℝ) ≤ 1 / 2
  · have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm (fun h => hs (Subtype.ext h)))
    have hc : (clampI (2 * (s : ℝ)) : ℝ) = 2 * (s : ℝ) :=
      clampI_of_mem ⟨by linarith, by linarith⟩
    simp only [lRay, pathAppend, ContinuousMap.coe_mk, ite_eq_left hhalf, hc,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    linarith
  · simp only [lRay, pathAppend, ContinuousMap.coe_mk, ite_eq_right hhalf,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    linarith

/-- Escape ray to the right from `(x, y)` (with `0 ≤ y` and `x + y = 1`) to `(2, 0)`.
Every point on the ray except its start has `re + im > 1`. -/
private theorem lRay_right_sum_gt_one {x y : ℝ} (hx : x < 2) (hy : 0 ≤ y) (hsum : x + y = 1)
    (s : I) (hs : s ≠ 0) :
    1 < (lRay x y 2 s).re + (lRay x y 2 s).im := by
  by_cases hhalf : (s : ℝ) ≤ 1 / 2
  · have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm (fun h => hs (Subtype.ext h)))
    have hc : (clampI (2 * (s : ℝ)) : ℝ) = 2 * (s : ℝ) :=
      clampI_of_mem ⟨by linarith, by linarith⟩
    simp only [lRay, pathAppend, ContinuousMap.coe_mk, ite_eq_left hhalf, hc,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    nlinarith
  · simp only [lRay, pathAppend, ContinuousMap.coe_mk, ite_eq_right hhalf,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    have h1 : 0 ≤ y * (1 - (clampI (2 * (s : ℝ) - 1) : ℝ)) :=
      mul_nonneg hy (sub_nonneg.mpr (clampI (2 * (s : ℝ) - 1)).property.2)
    linarith

/-- Divergence cases `(2, 0)` and `(2, 1)`: arc `a` enters `AB` at `x_a` and
exits `BC` (strictly between `B` and `C`), arc `b` enters `AB` at `x_b > x_a`
and ends on `AC` (allowing the apex `C`, excluding `A`). Then their open
subintervals meet inside `openTriangle A B C`. -/
theorem triangle_AB_to_BC_and_AC_meet
    (A B C : Point) (hd : triangleDet A B C ≠ 0)
    (a b : Arc) (a₀ a₁ b₀ b₁ : ℝ)
    (ha₀₁ : a₀ < a₁) (hb₀₁ : b₀ < b₁)
    (haStart : a.toFun a₀ ∈ closedSegment A B)
    (haFinish : a.toFun a₁ ∈ closedSegment B C)
    (hbStart : b.toFun b₀ ∈ closedSegment A B)
    (hbFinish : b.toFun b₁ ∈ closedSegment A C)
    (haStartA : a.toFun a₀ ≠ A) (haStartB : a.toFun a₀ ≠ B)
    (haFinishB : a.toFun a₁ ≠ B) (haFinishC : a.toFun a₁ ≠ C)
    (hbStartA : b.toFun b₀ ≠ A) (hbStartB : b.toFun b₀ ≠ B)
    (hbFinishA : b.toFun b₁ ≠ A)
    (haInside : ∀ t ∈ Set.Ioo a₀ a₁, a.toFun t ∈ openTriangle A B C)
    (hbInside : ∀ t ∈ Set.Ioo b₀ b₁, b.toFun t ∈ openTriangle A B C)
    (hOrder : (triangleChart A B C hd (a.toFun a₀)).1 <
      (triangleChart A B C hd (b.toFun b₀)).1) :
    ∃ u v, u ∈ Set.Ioo a₀ a₁ ∧ v ∈ Set.Ioo b₀ b₁ ∧ a.toFun u = b.toFun v := by
  let pa : I → ℝ := fun s => a₀ + (a₁ - a₀) * (s : ℝ)
  let pb : I → ℝ := fun s => b₀ + (b₁ - b₀) * (s : ℝ)
  let xa := (triangleChart A B C hd (a.toFun a₀)).1
  let xb := (triangleChart A B C hd (b.toFun b₀)).1
  let xa' := (triangleChart A B C hd (a.toFun a₁)).1
  let ya' := (triangleChart A B C hd (a.toFun a₁)).2
  let yb' := (triangleChart A B C hd (b.toFun b₁)).2
  have hxa := triangleChart_sideAB_strict A B C hd haStart haStartA haStartB
  have hxb := triangleChart_sideAB_strict A B C hd hbStart hbStartA hbStartB
  have hxa0 := (triangleChart_sideAB A B C hd haStart).1
  have hxb0 := (triangleChart_sideAB A B C hd hbStart).1
  have hBC := triangleChart_sideBC A B C hd haFinish
  have hBCs := triangleChart_sideBC_strict A B C hd haFinish haFinishB haFinishC
  have hAC := triangleChart_sideAC A B C hd hbFinish
  let AP : C(I, ℂ) := ⟨fun s => triangleChartC A B C hd (a.toFun (pa s)),
    (triangleChartC_continuous A B C hd).comp (a.continuous_toFun.comp (by fun_prop))⟩
  let BP : C(I, ℂ) := ⟨fun s => triangleChartC A B C hd (b.toFun (pb s)),
    (triangleChartC_continuous A B C hd).comp (b.continuous_toFun.comp (by fun_prop))⟩
  have hAP0 : AP 0 = (xa : ℂ) := by
    simp [AP, pa, triangleChartC, hxa0, xa]
  have hBP0 : BP 0 = (xb : ℂ) := by
    simp [BP, pb, triangleChartC, hxb0, xb]
  have hAP1 : AP 1 = (xa' : ℂ) + (ya' : ℂ) * Complex.I := by
    simp [AP, pa, triangleChartC, xa', ya']
  have hBP1 : BP 1 = (0 : ℂ) + (yb' : ℂ) * Complex.I := by
    simp [BP, pb, triangleChartC, hAC.1, yb']
  let revI : C(I, I) := ⟨fun s => ⟨1 - (s : ℝ), ⟨by linarith [s.property.2], by linarith [s.property.1]⟩⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  let Aext : C(I, ℂ) := pathAppend AP (lRay xa' ya' 2) (hAP1.trans (lRay_zero xa' ya' 2).symm)
  let BLeft : C(I, ℂ) := (lRay 0 yb' (-1)).comp revI
  let BRight : C(I, ℂ) := BP.comp revI
  have hBJoin : BLeft 1 = BRight 0 := by
    have hrev1 : revI 1 = 0 := Subtype.ext (by simp [revI])
    have hrev0 : revI 0 = 1 := Subtype.ext (by simp [revI])
    simp only [BLeft, BRight, ContinuousMap.comp_apply, hrev1, hrev0]
    exact (lRay_zero 0 yb' (-1)).trans hBP1.symm
  let BextRev : C(I, ℂ) := pathAppend BLeft BRight hBJoin
  have hAP_im : ∀ u : I, 0 ≤ (AP u).im := by
    intro u
    by_cases hu0 : u = 0
    · subst u; rw [hAP0]; simp
    · by_cases hu1 : u = 1
      · subst u; rw [hAP1]; simp; exact hBC.2.2
      · have huI : 0 < (u : ℝ) ∧ (u : ℝ) < 1 :=
          ⟨lt_of_le_of_ne u.property.1 (Ne.symm (fun h => hu0 (Subtype.ext h))),
           lt_of_le_of_ne u.property.2 (fun h => hu1 (Subtype.ext h))⟩
        have hin := haInside (pa u) ⟨by dsimp [pa]; nlinarith [huI.1, ha₀₁],
          by dsimp [pa]; nlinarith [huI.2, ha₀₁]⟩
        rw [show (AP u).im = (triangleChart A B C hd (a.toFun (pa u))).2 from
          triangleChartC_im A B C hd _]
        exact ((mem_openTriangle_iff_chart A B C _ hd).mp hin).2.1.le
  have hBP_im : ∀ v : I, 0 ≤ (BP v).im := by
    intro v
    by_cases hv0 : v = 0
    · subst v; rw [hBP0]; simp
    · by_cases hv1 : v = 1
      · subst v; rw [hBP1]; simp; exact hAC.2.1
      · have hvI : 0 < (v : ℝ) ∧ (v : ℝ) < 1 :=
          ⟨lt_of_le_of_ne v.property.1 (Ne.symm (fun h => hv0 (Subtype.ext h))),
           lt_of_le_of_ne v.property.2 (fun h => hv1 (Subtype.ext h))⟩
        have hin := hbInside (pb v) ⟨by dsimp [pb]; nlinarith [hvI.1, hb₀₁],
          by dsimp [pb]; nlinarith [hvI.2, hb₀₁]⟩
        rw [show (BP v).im = (triangleChart A B C hd (b.toFun (pb v))).2 from
          triangleChartC_im A B C hd _]
        exact ((mem_openTriangle_iff_chart A B C _ hd).mp hin).2.1.le
  have hA_im : ∀ s : I, 0 ≤ (Aext s).im := by
    intro s
    rcases pathAppend_mem s with ⟨u, hu⟩ | ⟨v, hv⟩
    · rw [show Aext s = AP u from hu]; exact hAP_im u
    · rw [show Aext s = lRay xa' ya' 2 v from hv]; exact lRay_im_nonneg hBC.2.2 v
  have hB_im : ∀ s : I, 0 ≤ (BextRev s).im := by
    intro s
    rcases pathAppend_mem s with ⟨u, hu⟩ | ⟨v, hv⟩
    · rw [show BextRev s = BLeft u from hu]; exact lRay_im_nonneg hAC.2.1 (revI u)
    · rw [show BextRev s = BRight v from hv]; exact hBP_im (revI v)
  obtain ⟨s, t, hmeet⟩ := halfplane_alternating_paths_meet BextRev Aext (-1) xa xb 2
    (by linarith [hxa.1]) hOrder (by linarith [hxb.2])
    (by rw [pathAppend_zero]; have hrev0 : revI 0 = 1 := Subtype.ext (by simp [revI]); simp only [BLeft, ContinuousMap.comp_apply, hrev0]; rw [lRay_one])
    (by rw [pathAppend_one]; have hrev1 : revI 1 = 0 := Subtype.ext (by simp [revI]); simp only [BRight, ContinuousMap.comp_apply, hrev1]; exact hBP0)
    (by rw [pathAppend_zero]; exact hAP0)
    (by rw [pathAppend_one]; exact lRay_one xa' ya' 2)
    hB_im hA_im
  have hAP_bounds : ∀ u : I, 0 ≤ (AP u).re ∧ (AP u).re + (AP u).im ≤ 1 := by
    intro u
    by_cases hu0 : u = 0
    · subst u; rw [hAP0]; simp; exact ⟨hxa.1.le, hxa.2.le⟩
    · by_cases hu1 : u = 1
      · subst u; rw [hAP1]; simp; exact ⟨hBC.2.1, hBC.1.le⟩
      · have huI : 0 < (u : ℝ) ∧ (u : ℝ) < 1 :=
          ⟨lt_of_le_of_ne u.property.1 (Ne.symm (fun h => hu0 (Subtype.ext h))),
           lt_of_le_of_ne u.property.2 (fun h => hu1 (Subtype.ext h))⟩
        have hc := (mem_openTriangle_iff_chart A B C _ hd).mp
          (haInside (pa u) ⟨by dsimp [pa]; nlinarith [huI.1, ha₀₁],
            by dsimp [pa]; nlinarith [huI.2, ha₀₁]⟩)
        rw [show (AP u).re = _ from triangleChartC_re A B C hd _,
            show (AP u).im = _ from triangleChartC_im A B C hd _]
        exact ⟨hc.1.le, hc.2.2.le⟩
  have hBP_bounds : ∀ v : I, 0 ≤ (BP v).re ∧ (BP v).re + (BP v).im ≤ 1 := by
    intro v
    by_cases hv0 : v = 0
    · subst v; rw [hBP0]; simp; exact ⟨hxb.1.le, hxb.2.le⟩
    · by_cases hv1 : v = 1
      · subst v; rw [hBP1]; simp; exact hAC.2.2
      · have hvI : 0 < (v : ℝ) ∧ (v : ℝ) < 1 :=
          ⟨lt_of_le_of_ne v.property.1 (Ne.symm (fun h => hv0 (Subtype.ext h))),
           lt_of_le_of_ne v.property.2 (fun h => hv1 (Subtype.ext h))⟩
        have hc := (mem_openTriangle_iff_chart A B C _ hd).mp
          (hbInside (pb v) ⟨by dsimp [pb]; nlinarith [hvI.1, hb₀₁],
            by dsimp [pb]; nlinarith [hvI.2, hb₀₁]⟩)
        rw [show (BP v).re = _ from triangleChartC_re A B C hd _,
            show (BP v).im = _ from triangleChartC_im A B C hd _]
        exact ⟨hc.1.le, hc.2.2.le⟩
  have hmeet_in : ∃ u v : I, AP u = BP v := by
    rcases pathAppend_mem t with ⟨u, hu⟩ | ⟨w, hw⟩
    · have hAt : Aext t = AP u := hu
      have hre : 0 ≤ (BextRev s).re := by rw [hmeet, hAt]; exact (hAP_bounds u).1
      rcases pathAppend_mem s with ⟨r, hr⟩ | ⟨v, hv⟩
      · have hBs : BextRev s = lRay 0 yb' (-1) (revI r) := hr
        by_cases h0 : revI r = 0
        · refine ⟨u, 1, ?_⟩
          rw [← hAt, ← hmeet, hBs, h0, lRay_zero, hBP1]; simp
        · rw [hBs] at hre
          exact False.elim (not_lt_of_ge hre (lRay_left_re_neg (revI r) h0))
      · refine ⟨u, revI v, ?_⟩
        rw [← hAt, ← hmeet, show BextRev s = BP (revI v) from hv]
    · have hAt : Aext t = lRay xa' ya' 2 w := hw
      by_cases hw0 : w = 0
      · have hA1 : Aext t = AP 1 := by rw [hAt, hw0, lRay_zero, hAP1]
        have hre : 0 ≤ (BextRev s).re := by rw [hmeet, hA1]; exact (hAP_bounds 1).1
        rcases pathAppend_mem s with ⟨r, hr⟩ | ⟨v, hv⟩
        · have hBs : BextRev s = lRay 0 yb' (-1) (revI r) := hr
          by_cases h0 : revI r = 0
          · refine ⟨1, 1, ?_⟩
            rw [← hA1, ← hmeet, hBs, h0, lRay_zero, hBP1]; simp
          · rw [hBs] at hre
            exact False.elim (not_lt_of_ge hre (lRay_left_re_neg (revI r) h0))
        · refine ⟨1, revI v, ?_⟩
          rw [← hA1, ← hmeet, show BextRev s = BP (revI v) from hv]
      · have hgt : 1 < (Aext t).re + (Aext t).im := by
          rw [hAt]
          exact lRay_right_sum_gt_one (by linarith [hBCs.2, hBC.1]) hBC.2.2 hBC.1 w hw0
        rw [← hmeet] at hgt
        rcases pathAppend_mem s with ⟨r, hr⟩ | ⟨v, hv⟩
        · have hBs : BextRev s = lRay 0 yb' (-1) (revI r) := hr
          rw [hBs] at hgt
          by_cases h0 : revI r = 0
          · rw [h0, lRay_zero] at hgt; simp at hgt; linarith [hAC.2.2]
          · have hre_neg := lRay_left_re_neg (y := yb') (revI r) h0
            have him_le := lRay_im_le (x₀ := 0) (x₁ := -1) hAC.2.1 (revI r)
            linarith [hAC.2.2]
        · have hBs : BextRev s = BP (revI v) := hv
          rw [hBs] at hgt
          linarith [(hBP_bounds (revI v)).2]
  obtain ⟨u, v, huv⟩ := hmeet_in
  have hpt : a.toFun (pa u) = b.toFun (pb v) := triangleChartC_injective A B C hd huv
  have hu0 : u ≠ 0 := by
    intro h; subst u
    have him : (BP v).im = 0 := by rw [← huv, hAP0]; simp
    by_cases hv0 : v = 0
    · subst v
      have hre := congrArg Complex.re huv
      rw [hAP0, hBP0] at hre; simp at hre; linarith
    · by_cases hv1 : v = 1
      · subst v
        rw [hBP1] at him; simp at him
        apply hbFinishA
        apply (triangleChart A B C hd).injective
        rw [triangleChart_A]; exact Prod.ext hAC.1 him
      · have hvI : 0 < (v : ℝ) ∧ (v : ℝ) < 1 :=
          ⟨lt_of_le_of_ne v.property.1 (Ne.symm (fun h => hv0 (Subtype.ext h))),
           lt_of_le_of_ne v.property.2 (fun h => hv1 (Subtype.ext h))⟩
        have hc := (mem_openTriangle_iff_chart A B C _ hd).mp
          (hbInside (pb v) ⟨by dsimp [pb]; nlinarith [hvI.1, hb₀₁],
            by dsimp [pb]; nlinarith [hvI.2, hb₀₁]⟩)
        rw [show (BP v).im = _ from triangleChartC_im A B C hd _] at him
        linarith [hc.2.1]
  have hu1 : u ≠ 1 := by
    intro h; subst u
    have hsum : (BP v).re + (BP v).im = 1 := by
      rw [← huv, hAP1]; simp; exact hBC.1
    by_cases hv0 : v = 0
    · subst v; rw [hBP0] at hsum; simp at hsum; linarith [hxb.2]
    · by_cases hv1 : v = 1
      · subst v
        have hre := congrArg Complex.re huv
        rw [hAP1, hBP1] at hre; simp at hre; linarith [hBCs.1]
      · have hvI : 0 < (v : ℝ) ∧ (v : ℝ) < 1 :=
          ⟨lt_of_le_of_ne v.property.1 (Ne.symm (fun h => hv0 (Subtype.ext h))),
           lt_of_le_of_ne v.property.2 (fun h => hv1 (Subtype.ext h))⟩
        have hc := (mem_openTriangle_iff_chart A B C _ hd).mp
          (hbInside (pb v) ⟨by dsimp [pb]; nlinarith [hvI.1, hb₀₁],
            by dsimp [pb]; nlinarith [hvI.2, hb₀₁]⟩)
        rw [show (BP v).re = _ from triangleChartC_re A B C hd _,
            show (BP v).im = _ from triangleChartC_im A B C hd _] at hsum
        linarith [hc.2.2]
  have hv0 : v ≠ 0 := by
    intro h; subst v
    have him : (AP u).im = 0 := by rw [huv, hBP0]; simp
    have huI : 0 < (u : ℝ) ∧ (u : ℝ) < 1 :=
      ⟨lt_of_le_of_ne u.property.1 (Ne.symm (fun h => hu0 (Subtype.ext h))),
       lt_of_le_of_ne u.property.2 (fun h => hu1 (Subtype.ext h))⟩
    have hc := (mem_openTriangle_iff_chart A B C _ hd).mp
      (haInside (pa u) ⟨by dsimp [pa]; nlinarith [huI.1, ha₀₁],
        by dsimp [pa]; nlinarith [huI.2, ha₀₁]⟩)
    rw [show (AP u).im = _ from triangleChartC_im A B C hd _] at him
    linarith [hc.2.1]
  have hv1 : v ≠ 1 := by
    intro h; subst v
    have hre : (AP u).re = 0 := by rw [huv, hBP1]; simp
    have huI : 0 < (u : ℝ) ∧ (u : ℝ) < 1 :=
      ⟨lt_of_le_of_ne u.property.1 (Ne.symm (fun h => hu0 (Subtype.ext h))),
       lt_of_le_of_ne u.property.2 (fun h => hu1 (Subtype.ext h))⟩
    have hc := (mem_openTriangle_iff_chart A B C _ hd).mp
      (haInside (pa u) ⟨by dsimp [pa]; nlinarith [huI.1, ha₀₁],
        by dsimp [pa]; nlinarith [huI.2, ha₀₁]⟩)
    rw [show (AP u).re = _ from triangleChartC_re A B C hd _] at hre
    linarith [hc.1]
  have huI : 0 < (u : ℝ) ∧ (u : ℝ) < 1 :=
    ⟨lt_of_le_of_ne u.property.1 (Ne.symm (fun h => hu0 (Subtype.ext h))),
     lt_of_le_of_ne u.property.2 (fun h => hu1 (Subtype.ext h))⟩
  have hvI : 0 < (v : ℝ) ∧ (v : ℝ) < 1 :=
    ⟨lt_of_le_of_ne v.property.1 (Ne.symm (fun h => hv0 (Subtype.ext h))),
     lt_of_le_of_ne v.property.2 (fun h => hv1 (Subtype.ext h))⟩
  exact ⟨pa u, pb v,
    ⟨by dsimp [pa]; nlinarith [huI.1, ha₀₁], by dsimp [pa]; nlinarith [huI.2, ha₀₁]⟩,
    ⟨by dsimp [pb]; nlinarith [hvI.1, hb₀₁], by dsimp [pb]; nlinarith [hvI.2, hb₀₁]⟩,
    hpt⟩

/-- Divergence case `(1, 0)`: arc `a` enters `AB` at `x_a` and terminates at the
apex `C = (0, 1)`, arc `b` enters `AB` at `x_b > x_a` and exits `AC` strictly
between `A` and `C`. Then their open subintervals meet inside `openTriangle A B C`. -/
theorem triangle_AB_to_C_and_AC_meet
    (A B C : Point) (hd : triangleDet A B C ≠ 0)
    (a b : Arc) (a₀ a₁ b₀ b₁ : ℝ)
    (ha₀₁ : a₀ < a₁) (hb₀₁ : b₀ < b₁)
    (haStart : a.toFun a₀ ∈ closedSegment A B)
    (haFinish : a.toFun a₁ = C)
    (hbStart : b.toFun b₀ ∈ closedSegment A B)
    (hbFinish : b.toFun b₁ ∈ closedSegment A C)
    (haStartA : a.toFun a₀ ≠ A) (haStartB : a.toFun a₀ ≠ B)
    (hbStartA : b.toFun b₀ ≠ A) (hbStartB : b.toFun b₀ ≠ B)
    (hbFinishA : b.toFun b₁ ≠ A) (hbFinishC : b.toFun b₁ ≠ C)
    (haInside : ∀ t ∈ Set.Ioo a₀ a₁, a.toFun t ∈ openTriangle A B C)
    (hbInside : ∀ t ∈ Set.Ioo b₀ b₁, b.toFun t ∈ openTriangle A B C)
    (hOrder : (triangleChart A B C hd (a.toFun a₀)).1 <
      (triangleChart A B C hd (b.toFun b₀)).1) :
    ∃ u v, u ∈ Set.Ioo a₀ a₁ ∧ v ∈ Set.Ioo b₀ b₁ ∧ a.toFun u = b.toFun v := by
  let pa : I → ℝ := fun s => a₀ + (a₁ - a₀) * (s : ℝ)
  let pb : I → ℝ := fun s => b₀ + (b₁ - b₀) * (s : ℝ)
  let xa := (triangleChart A B C hd (a.toFun a₀)).1
  let xb := (triangleChart A B C hd (b.toFun b₀)).1
  let yb' := (triangleChart A B C hd (b.toFun b₁)).2
  have hxa := triangleChart_sideAB_strict A B C hd haStart haStartA haStartB
  have hxb := triangleChart_sideAB_strict A B C hd hbStart hbStartA hbStartB
  have hxa0 := (triangleChart_sideAB A B C hd haStart).1
  have hxb0 := (triangleChart_sideAB A B C hd hbStart).1
  have hAC := triangleChart_sideAC A B C hd hbFinish
  have hACs := triangleChart_sideAC_strict A B C hd hbFinish hbFinishA hbFinishC
  let AP : C(I, ℂ) := ⟨fun s => triangleChartC A B C hd (a.toFun (pa s)),
    (triangleChartC_continuous A B C hd).comp (a.continuous_toFun.comp (by fun_prop))⟩
  let BP : C(I, ℂ) := ⟨fun s => triangleChartC A B C hd (b.toFun (pb s)),
    (triangleChartC_continuous A B C hd).comp (b.continuous_toFun.comp (by fun_prop))⟩
  have hAP0 : AP 0 = (xa : ℂ) := by simp [AP, pa, triangleChartC, hxa0, xa]
  have hBP0 : BP 0 = (xb : ℂ) := by simp [BP, pb, triangleChartC, hxb0, xb]
  have hAP1 : AP 1 = (0 : ℂ) + (1 : ℂ) * Complex.I := by
    simp [AP, pa, haFinish, triangleChartC, triangleChart_C]
  have hBP1 : BP 1 = (0 : ℂ) + (yb' : ℂ) * Complex.I := by
    simp [BP, pb, triangleChartC, hAC.1, yb']
  let revI : C(I, I) := ⟨fun s => ⟨1 - (s : ℝ), ⟨by linarith [s.property.2], by linarith [s.property.1]⟩⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  let Aext : C(I, ℂ) := pathAppend AP (lRay 0 1 2) (hAP1.trans (by rw [lRay_zero]; simp))
  let BLeft : C(I, ℂ) := (lRay 0 yb' (-1)).comp revI
  let BRight : C(I, ℂ) := BP.comp revI
  have hBJoin : BLeft 1 = BRight 0 := by
    have hrev1 : revI 1 = 0 := Subtype.ext (by simp [revI])
    have hrev0 : revI 0 = 1 := Subtype.ext (by simp [revI])
    simp only [BLeft, BRight, ContinuousMap.comp_apply, hrev1, hrev0]
    exact (lRay_zero 0 yb' (-1)).trans hBP1.symm
  let BextRev : C(I, ℂ) := pathAppend BLeft BRight hBJoin
  have hAP_im : ∀ u : I, 0 ≤ (AP u).im := by
    intro u
    by_cases hu0 : u = 0
    · subst u; rw [hAP0]; simp
    · by_cases hu1 : u = 1
      · subst u; rw [hAP1]; simp
      · have huI : 0 < (u : ℝ) ∧ (u : ℝ) < 1 :=
          ⟨lt_of_le_of_ne u.property.1 (Ne.symm (fun h => hu0 (Subtype.ext h))),
           lt_of_le_of_ne u.property.2 (fun h => hu1 (Subtype.ext h))⟩
        have hin := haInside (pa u) ⟨by dsimp [pa]; nlinarith [huI.1, ha₀₁],
          by dsimp [pa]; nlinarith [huI.2, ha₀₁]⟩
        rw [show (AP u).im = (triangleChart A B C hd (a.toFun (pa u))).2 from
          triangleChartC_im A B C hd _]
        exact ((mem_openTriangle_iff_chart A B C _ hd).mp hin).2.1.le
  have hBP_im : ∀ v : I, 0 ≤ (BP v).im := by
    intro v
    by_cases hv0 : v = 0
    · subst v; rw [hBP0]; simp
    · by_cases hv1 : v = 1
      · subst v; rw [hBP1]; simp; exact hAC.2.1
      · have hvI : 0 < (v : ℝ) ∧ (v : ℝ) < 1 :=
          ⟨lt_of_le_of_ne v.property.1 (Ne.symm (fun h => hv0 (Subtype.ext h))),
           lt_of_le_of_ne v.property.2 (fun h => hv1 (Subtype.ext h))⟩
        have hin := hbInside (pb v) ⟨by dsimp [pb]; nlinarith [hvI.1, hb₀₁],
          by dsimp [pb]; nlinarith [hvI.2, hb₀₁]⟩
        rw [show (BP v).im = (triangleChart A B C hd (b.toFun (pb v))).2 from
          triangleChartC_im A B C hd _]
        exact ((mem_openTriangle_iff_chart A B C _ hd).mp hin).2.1.le
  have hA_im : ∀ s : I, 0 ≤ (Aext s).im := by
    intro s
    rcases pathAppend_mem s with ⟨u, hu⟩ | ⟨v, hv⟩
    · rw [show Aext s = AP u from hu]; exact hAP_im u
    · rw [show Aext s = lRay 0 1 2 v from hv]; exact lRay_im_nonneg (by norm_num) v
  have hB_im : ∀ s : I, 0 ≤ (BextRev s).im := by
    intro s
    rcases pathAppend_mem s with ⟨u, hu⟩ | ⟨v, hv⟩
    · rw [show BextRev s = BLeft u from hu]; exact lRay_im_nonneg hAC.2.1 (revI u)
    · rw [show BextRev s = BRight v from hv]; exact hBP_im (revI v)
  obtain ⟨s, t, hmeet⟩ := halfplane_alternating_paths_meet BextRev Aext (-1) xa xb 2
    (by linarith [hxa.1]) hOrder (by linarith [hxb.2])
    (by rw [pathAppend_zero]; have hrev0 : revI 0 = 1 := Subtype.ext (by simp [revI]); simp only [BLeft, ContinuousMap.comp_apply, hrev0]; rw [lRay_one])
    (by rw [pathAppend_one]; have hrev1 : revI 1 = 0 := Subtype.ext (by simp [revI]); simp only [BRight, ContinuousMap.comp_apply, hrev1]; exact hBP0)
    (by rw [pathAppend_zero]; exact hAP0)
    (by rw [pathAppend_one]; exact lRay_one 0 1 2)
    hB_im hA_im
  have hAP_bounds : ∀ u : I, 0 ≤ (AP u).re ∧ (AP u).re + (AP u).im ≤ 1 := by
    intro u
    by_cases hu0 : u = 0
    · subst u; rw [hAP0]; simp; exact ⟨hxa.1.le, hxa.2.le⟩
    · by_cases hu1 : u = 1
      · subst u; rw [hAP1]; simp
      · have huI : 0 < (u : ℝ) ∧ (u : ℝ) < 1 :=
          ⟨lt_of_le_of_ne u.property.1 (Ne.symm (fun h => hu0 (Subtype.ext h))),
           lt_of_le_of_ne u.property.2 (fun h => hu1 (Subtype.ext h))⟩
        have hc := (mem_openTriangle_iff_chart A B C _ hd).mp
          (haInside (pa u) ⟨by dsimp [pa]; nlinarith [huI.1, ha₀₁],
            by dsimp [pa]; nlinarith [huI.2, ha₀₁]⟩)
        rw [show (AP u).re = _ from triangleChartC_re A B C hd _,
            show (AP u).im = _ from triangleChartC_im A B C hd _]
        exact ⟨hc.1.le, hc.2.2.le⟩
  have hBP_bounds : ∀ v : I, 0 ≤ (BP v).re ∧ (BP v).re + (BP v).im ≤ 1 := by
    intro v
    by_cases hv0 : v = 0
    · subst v; rw [hBP0]; simp; exact ⟨hxb.1.le, hxb.2.le⟩
    · by_cases hv1 : v = 1
      · subst v; rw [hBP1]; simp; exact hAC.2.2
      · have hvI : 0 < (v : ℝ) ∧ (v : ℝ) < 1 :=
          ⟨lt_of_le_of_ne v.property.1 (Ne.symm (fun h => hv0 (Subtype.ext h))),
           lt_of_le_of_ne v.property.2 (fun h => hv1 (Subtype.ext h))⟩
        have hc := (mem_openTriangle_iff_chart A B C _ hd).mp
          (hbInside (pb v) ⟨by dsimp [pb]; nlinarith [hvI.1, hb₀₁],
            by dsimp [pb]; nlinarith [hvI.2, hb₀₁]⟩)
        rw [show (BP v).re = _ from triangleChartC_re A B C hd _,
            show (BP v).im = _ from triangleChartC_im A B C hd _]
        exact ⟨hc.1.le, hc.2.2.le⟩
  have hmeet_in : ∃ u v : I, AP u = BP v := by
    rcases pathAppend_mem t with ⟨u, hu⟩ | ⟨w, hw⟩
    · have hAt : Aext t = AP u := hu
      have hre : 0 ≤ (BextRev s).re := by rw [hmeet, hAt]; exact (hAP_bounds u).1
      rcases pathAppend_mem s with ⟨r, hr⟩ | ⟨v, hv⟩
      · have hBs : BextRev s = lRay 0 yb' (-1) (revI r) := hr
        by_cases h0 : revI r = 0
        · refine ⟨u, 1, ?_⟩
          rw [← hAt, ← hmeet, hBs, h0, lRay_zero, hBP1]; simp
        · rw [hBs] at hre
          exact False.elim (not_lt_of_ge hre (lRay_left_re_neg (revI r) h0))
      · refine ⟨u, revI v, ?_⟩
        rw [← hAt, ← hmeet, show BextRev s = BP (revI v) from hv]
    · have hAt : Aext t = lRay 0 1 2 w := hw
      by_cases hw0 : w = 0
      · have hA1 : Aext t = AP 1 := by rw [hAt, hw0, lRay_zero, hAP1]; simp
        have hre : 0 ≤ (BextRev s).re := by rw [hmeet, hA1]; exact (hAP_bounds 1).1
        rcases pathAppend_mem s with ⟨r, hr⟩ | ⟨v, hv⟩
        · have hBs : BextRev s = lRay 0 yb' (-1) (revI r) := hr
          by_cases h0 : revI r = 0
          · refine ⟨1, 1, ?_⟩
            rw [← hA1, ← hmeet, hBs, h0, lRay_zero, hBP1]; simp
          · rw [hBs] at hre
            exact False.elim (not_lt_of_ge hre (lRay_left_re_neg (revI r) h0))
        · refine ⟨1, revI v, ?_⟩
          rw [← hA1, ← hmeet, show BextRev s = BP (revI v) from hv]
      · have hgt : 1 < (Aext t).re + (Aext t).im := by
          rw [hAt]
          exact lRay_right_sum_gt_one (by norm_num) (by norm_num) (by norm_num) w hw0
        rw [← hmeet] at hgt
        rcases pathAppend_mem s with ⟨r, hr⟩ | ⟨v, hv⟩
        · have hBs : BextRev s = lRay 0 yb' (-1) (revI r) := hr
          rw [hBs] at hgt
          by_cases h0 : revI r = 0
          · rw [h0, lRay_zero] at hgt; simp at hgt; linarith [hACs.2]
          · have hre_neg := lRay_left_re_neg (y := yb') (revI r) h0
            have him_le := lRay_im_le (x₀ := 0) (x₁ := -1) hAC.2.1 (revI r)
            linarith [hACs.2]
        · have hBs : BextRev s = BP (revI v) := hv
          rw [hBs] at hgt
          linarith [(hBP_bounds (revI v)).2]
  obtain ⟨u, v, huv⟩ := hmeet_in
  have hpt : a.toFun (pa u) = b.toFun (pb v) := triangleChartC_injective A B C hd huv
  have hu0 : u ≠ 0 := by
    intro h; subst u
    have him : (BP v).im = 0 := by rw [← huv, hAP0]; simp
    by_cases hv0 : v = 0
    · subst v
      have hre := congrArg Complex.re huv
      rw [hAP0, hBP0] at hre; simp at hre; linarith
    · by_cases hv1 : v = 1
      · subst v; rw [hBP1] at him; simp at him; linarith [hACs.1]
      · have hvI : 0 < (v : ℝ) ∧ (v : ℝ) < 1 :=
          ⟨lt_of_le_of_ne v.property.1 (Ne.symm (fun h => hv0 (Subtype.ext h))),
           lt_of_le_of_ne v.property.2 (fun h => hv1 (Subtype.ext h))⟩
        have hc := (mem_openTriangle_iff_chart A B C _ hd).mp
          (hbInside (pb v) ⟨by dsimp [pb]; nlinarith [hvI.1, hb₀₁],
            by dsimp [pb]; nlinarith [hvI.2, hb₀₁]⟩)
        rw [show (BP v).im = _ from triangleChartC_im A B C hd _] at him
        linarith [hc.2.1]
  have hu1 : u ≠ 1 := by
    intro h; subst u
    have hsum : (BP v).re + (BP v).im = 1 := by rw [← huv, hAP1]; simp
    by_cases hv0 : v = 0
    · subst v; rw [hBP0] at hsum; simp at hsum; linarith [hxb.2]
    · by_cases hv1 : v = 1
      · subst v; rw [hBP1] at hsum; simp at hsum; linarith [hACs.2]
      · have hvI : 0 < (v : ℝ) ∧ (v : ℝ) < 1 :=
          ⟨lt_of_le_of_ne v.property.1 (Ne.symm (fun h => hv0 (Subtype.ext h))),
           lt_of_le_of_ne v.property.2 (fun h => hv1 (Subtype.ext h))⟩
        have hc := (mem_openTriangle_iff_chart A B C _ hd).mp
          (hbInside (pb v) ⟨by dsimp [pb]; nlinarith [hvI.1, hb₀₁],
            by dsimp [pb]; nlinarith [hvI.2, hb₀₁]⟩)
        rw [show (BP v).re = _ from triangleChartC_re A B C hd _,
            show (BP v).im = _ from triangleChartC_im A B C hd _] at hsum
        linarith [hc.2.2]
  have hv0 : v ≠ 0 := by
    intro h; subst v
    have him : (AP u).im = 0 := by rw [huv, hBP0]; simp
    have huI : 0 < (u : ℝ) ∧ (u : ℝ) < 1 :=
      ⟨lt_of_le_of_ne u.property.1 (Ne.symm (fun h => hu0 (Subtype.ext h))),
       lt_of_le_of_ne u.property.2 (fun h => hu1 (Subtype.ext h))⟩
    have hc := (mem_openTriangle_iff_chart A B C _ hd).mp
      (haInside (pa u) ⟨by dsimp [pa]; nlinarith [huI.1, ha₀₁],
        by dsimp [pa]; nlinarith [huI.2, ha₀₁]⟩)
    rw [show (AP u).im = _ from triangleChartC_im A B C hd _] at him
    linarith [hc.2.1]
  have hv1 : v ≠ 1 := by
    intro h; subst v
    have hre : (AP u).re = 0 := by rw [huv, hBP1]; simp
    have huI : 0 < (u : ℝ) ∧ (u : ℝ) < 1 :=
      ⟨lt_of_le_of_ne u.property.1 (Ne.symm (fun h => hu0 (Subtype.ext h))),
       lt_of_le_of_ne u.property.2 (fun h => hu1 (Subtype.ext h))⟩
    have hc := (mem_openTriangle_iff_chart A B C _ hd).mp
      (haInside (pa u) ⟨by dsimp [pa]; nlinarith [huI.1, ha₀₁],
        by dsimp [pa]; nlinarith [huI.2, ha₀₁]⟩)
    rw [show (AP u).re = _ from triangleChartC_re A B C hd _] at hre
    linarith [hc.1]
  have huI : 0 < (u : ℝ) ∧ (u : ℝ) < 1 :=
    ⟨lt_of_le_of_ne u.property.1 (Ne.symm (fun h => hu0 (Subtype.ext h))),
     lt_of_le_of_ne u.property.2 (fun h => hu1 (Subtype.ext h))⟩
  have hvI : 0 < (v : ℝ) ∧ (v : ℝ) < 1 :=
    ⟨lt_of_le_of_ne v.property.1 (Ne.symm (fun h => hv0 (Subtype.ext h))),
     lt_of_le_of_ne v.property.2 (fun h => hv1 (Subtype.ext h))⟩
  exact ⟨pa u, pb v,
    ⟨by dsimp [pa]; nlinarith [huI.1, ha₀₁], by dsimp [pa]; nlinarith [huI.2, ha₀₁]⟩,
    ⟨by dsimp [pb]; nlinarith [hvI.1, hb₀₁], by dsimp [pb]; nlinarith [hvI.2, hb₀₁]⟩,
    hpt⟩

end PSS.Topology

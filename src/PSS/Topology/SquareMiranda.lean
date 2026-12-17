module

public import PSS.Topology.SquareCircleLift
public import PSS.Topology.Basic

@[expose] public section
open unitInterval
noncomputable section
namespace PSS.Topology

/-- An interval-valued continuous lift cannot leave a component between
two forbidden real values. -/
theorem stay_between_forbidden {f : I → ℝ} (hc : Continuous f)
    (a b : ℝ) (t0 : I) (h0 : a < f t0 ∧ f t0 < b)
    (ha : ∀ t, f t ≠ a) (hb : ∀ t, f t ≠ b) :
    ∀ t, a < f t ∧ f t < b := by
  intro t
  constructor
  · by_contra! h
    obtain ⟨u, hu⟩ := intermediate_value_univ t t0 hc
      (show a ∈ Set.Icc (f t) (f t0) from ⟨h, h0.1.le⟩)
    exact ha u hu
  · by_contra! h
    obtain ⟨u, hu⟩ := intermediate_value_univ t0 t hc
      (show b ∈ Set.Icc (f t0) (f t) from ⟨h0.2.le, h⟩)
    exact hb u hu

/-- Strict two-dimensional Poincaré–Miranda on a square. -/
theorem square_zero_of_strict_boundary_signs (F : C(I × I, ℂ))
    (hl : ∀ t : I, (F (0,t)).re < 0)
    (hr : ∀ t : I, 0 < (F (1,t)).re)
    (hb : ∀ s : I, (F (s,0)).im < 0)
    (ht : ∀ s : I, 0 < (F (s,1)).im) :
    ∃ z : I × I, F z = 0 := by
  by_contra! hn
  let N : I × I → ℂ := fun z => F z / (‖F z‖ : ℂ)
  have hN : Continuous N := by
    apply F.continuous.div (by fun_prop)
    intro z
    exact_mod_cast norm_ne_zero_iff.mpr (hn z)
  have hnorm : ∀ z, ‖N z‖ = 1 := by
    intro z
    dsimp only [N]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hn z))]
  have hmem : ∀ z, N z ∈ Submonoid.unitSphere ℂ := fun z => mem_sphere_zero_iff_norm.mpr (hnorm z)
  let H : C(I × I, Circle) := ⟨fun z => ⟨N z, hmem z⟩, hN.subtype_mk hmem⟩
  obtain ⟨L, hL⟩ := square_circle_lift H
  let c : ℝ := Complex.arg (N (1,1))
  let A : I × I → ℝ := fun z => L z - L (1,1) + c
  have hA : Continuous A := by fun_prop
  have hE (z : I × I) : Circle.exp (L z) = H z := congr_fun hL z
  have hC : Circle.exp c = H (1,1) := Circle.exp_arg (H (1,1))
  have hAN (z : I × I) : Circle.exp (A z) = H z := by
    dsimp only [A]
    rw [Circle.exp_add, Circle.exp_sub, hE, hE, hC, div_mul_cancel]
  have hre (z : I × I) : Real.cos (A z) = (F z).re / ‖F z‖ := by
    have he := congrArg (fun q : Circle => (q : ℂ).re) (hAN z)
    change (Complex.exp ((A z : ℂ) * Complex.I)).re = (N z).re at he
    rw [Complex.exp_mul_I] at he
    simpa [N, Complex.div_ofReal_re, ← Complex.ofReal_cos] using he
  have him (z : I × I) : Real.sin (A z) = (F z).im / ‖F z‖ := by
    have he := congrArg (fun q : Circle => (q : ℂ).im) (hAN z)
    change (Complex.exp ((A z : ℂ) * Complex.I)).im = (N z).im at he
    rw [Complex.exp_mul_I] at he
    simpa [N, Complex.div_ofReal_im, ← Complex.ofReal_sin] using he
  have hleft (t : I) : Real.cos (A (0,t)) < 0 := by
    rw [hre]; exact div_neg_of_neg_of_pos (hl t) (norm_pos_iff.mpr (hn _))
  have hright (t : I) : 0 < Real.cos (A (1,t)) := by
    rw [hre]; exact div_pos (hr t) (norm_pos_iff.mpr (hn _))
  have hbottom (s : I) : Real.sin (A (s,0)) < 0 := by
    rw [him]; exact div_neg_of_neg_of_pos (hb s) (norm_pos_iff.mpr (hn _))
  have htop (s : I) : 0 < Real.sin (A (s,1)) := by
    rw [him]; exact div_pos (ht s) (norm_pos_iff.mpr (hn _))
  have hstart : A (1,1) = c := by simp [A]
  have hcn : 0 < c := by
    have hi : 0 < (N (1,1)).im := by
      dsimp only [N]; rw [Complex.div_ofReal_im]
      exact div_pos (ht 1) (norm_pos_iff.mpr (hn _))
    have hnon := Complex.arg_nonneg_iff.mpr hi.le
    refine lt_of_le_of_ne hnon ?_
    intro he
    exact hi.ne' ((Complex.arg_eq_zero_iff.mp he.symm).2)
  have hcp : c < Real.pi / 2 := by
    apply Complex.arg_lt_pi_div_two_iff.mpr
    left
    dsimp only [N]; rw [Complex.div_ofReal_re]
    exact div_pos (hr 1) (norm_pos_iff.mpr (hn _))
  have htoprange : ∀ s : I, 0 < A (s,1) ∧ A (s,1) < Real.pi :=
    stay_between_forbidden (by fun_prop) 0 Real.pi 1
      (by rw [hstart]; exact ⟨hcn, by linarith [Real.pi_pos]⟩)
      (by intro s he; have h := htop s; rw [he, Real.sin_zero] at h; exact (lt_irrefl _ h))
      (by intro s he; have h := htop s; rw [he, Real.sin_pi] at h; exact (lt_irrefl _ h))
  have hTL : Real.pi / 2 < A (0,1) ∧ A (0,1) < Real.pi + Real.pi / 2 := by
    have h := htoprange 0
    refine ⟨?_, by linarith [Real.pi_pos]⟩
    by_contra! he
    have hh := Real.cos_nonneg_of_mem_Icc (x := A (0,1)) ⟨by linarith [Real.pi_pos,h.1], he⟩
    linarith [hleft 1]
  have hcos3 : Real.cos (Real.pi + Real.pi / 2) = 0 := by
    rw [add_comm, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hleftrange : ∀ t : I, Real.pi / 2 < A (0,t) ∧ A (0,t) < Real.pi + Real.pi / 2 :=
    stay_between_forbidden (by fun_prop) (Real.pi / 2) (Real.pi + Real.pi / 2) 1 hTL
      (by intro t he; have h := hleft t; rw [he,Real.cos_pi_div_two] at h; exact (lt_irrefl _ h))
      (by intro t he; have h := hleft t; rw [he,hcos3] at h; exact (lt_irrefl _ h))
  have hBL : Real.pi < A (0,0) ∧ A (0,0) < 2 * Real.pi := by
    have h := hleftrange 0
    refine ⟨?_, by linarith [Real.pi_pos]⟩
    by_contra! he
    have hh := Real.sin_nonneg_of_nonneg_of_le_pi (x := A (0,0)) (by linarith [Real.pi_pos,h.1]) he
    linarith [hbottom 0]
  have hbottomrange : ∀ s : I, Real.pi < A (s,0) ∧ A (s,0) < 2 * Real.pi :=
    stay_between_forbidden (by fun_prop) Real.pi (2 * Real.pi) 0 hBL
      (by intro s he; have h := hbottom s; rw [he,Real.sin_pi] at h; exact (lt_irrefl _ h))
      (by intro s he; have h := hbottom s; rw [he,Real.sin_two_pi] at h; exact (lt_irrefl _ h))
  have hBR : Real.pi + Real.pi / 2 < A (1,0) ∧ A (1,0) < 2 * Real.pi + Real.pi / 2 := by
    have h := hbottomrange 1
    refine ⟨?_, by linarith [Real.pi_pos]⟩
    by_contra! he
    have hh := Real.cos_nonpos_of_pi_div_two_le_of_le (x := A (1,0)) (by linarith [Real.pi_pos,h.1]) he
    linarith [hright 0]
  have hcos5 : Real.cos (2 * Real.pi + Real.pi / 2) = 0 := by
    rw [add_comm, Real.cos_add_two_pi, Real.cos_pi_div_two]
  have hrightRange := stay_between_forbidden (f := fun t : I => A (1,t))
    (by fun_prop) (Real.pi + Real.pi / 2) (2 * Real.pi + Real.pi / 2) 0 hBR
    (by intro t he; have h := hright t; rw [he,hcos3] at h; exact (lt_irrefl _ h))
    (by intro t he; have h := hright t; rw [he,hcos5] at h; exact (lt_irrefl _ h))
  have hend := (hrightRange 1).1
  rw [hstart] at hend
  linarith [Real.pi_pos]


/-- Arbitrary continuous paths crossing opposite pairs of sides of the
unit square must meet, with both meeting parameters in the interior.
No injectivity, differentiability or coordinate monotonicity is assumed.
The transverse coordinate of each path is strictly between 0 and 1
throughout, including at its endpoints. -/
theorem rectangle_crossing_interior
    (a b : C(I, ℝ × ℝ))
    (ha0 : (a 0).1 = 0) (ha1 : (a 1).1 = 1)
    (hb0 : (b 0).2 = 0) (hb1 : (b 1).2 = 1)
    (hay : ∀ s : I, 0 < (a s).2 ∧ (a s).2 < 1)
    (hbx : ∀ t : I, 0 < (b t).1 ∧ (b t).1 < 1) :
    ∃ s t : I, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧
      0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ a s = b t := by
  let F : C(I × I, ℂ) := ⟨fun z =>
    (↑((a z.1).1 - (b z.2).1) : ℂ) + ↑((b z.2).2 - (a z.1).2) * Complex.I, by fun_prop⟩
  have hL (t : I) : (F (0,t)).re < 0 := by
    simp only [F, ContinuousMap.coe_mk, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [ha0]; linarith [(hbx t).1]
  have hR (t : I) : 0 < (F (1,t)).re := by
    simp only [F, ContinuousMap.coe_mk, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [ha1]; linarith [(hbx t).2]
  have hB (s : I) : (F (s,0)).im < 0 := by
    simp only [F, ContinuousMap.coe_mk, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    rw [hb0]; linarith [(hay s).1]
  have hT (s : I) : 0 < (F (s,1)).im := by
    simp only [F, ContinuousMap.coe_mk, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    rw [hb1]; linarith [(hay s).2]
  obtain ⟨⟨s,t⟩,h⟩ := square_zero_of_strict_boundary_signs F hL hR hB hT
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  simp [F, Complex.mul_re] at hx
  simp [F, Complex.mul_im] at hy
  have hEq : a s = b t := Prod.ext (by linarith) (by linarith)
  have hs0 : (s : ℝ) ≠ 0 := by
    intro he
    have hh : s = 0 := Subtype.ext he
    subst s
    rw [ha0] at hx
    linarith [(hbx t).1]
  have hs1 : (s : ℝ) ≠ 1 := by
    intro he
    have hh : s = 1 := Subtype.ext he
    subst s
    rw [ha1] at hx
    linarith [(hbx t).2]
  have ht0 : (t : ℝ) ≠ 0 := by
    intro he
    have hh : t = 0 := Subtype.ext he
    subst t
    rw [hb0] at hy
    linarith [(hay s).1]
  have ht1 : (t : ℝ) ≠ 1 := by
    intro he
    have hh : t = 1 := Subtype.ext he
    subst t
    rw [hb1] at hy
    linarith [(hay s).2]
  exact ⟨s,t,lt_of_le_of_ne s.property.1 hs0.symm,
    lt_of_le_of_ne s.property.2 hs1,lt_of_le_of_ne t.property.1 ht0.symm,
    lt_of_le_of_ne t.property.2 ht1,hEq⟩


/-- Connect the rectangle theorem to the project's topological arcs. -/
theorem arc_rectangle_interiorMeet (a b : Arc)
    (ha0 : (a.start).1 = 0) (ha1 : (a.finish).1 = 1)
    (hb0 : (b.start).2 = 0) (hb1 : (b.finish).2 = 1)
    (hay : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (a.toFun s).2 ∧ (a.toFun s).2 < 1)
    (hbx : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (b.toFun t).1 ∧ (b.toFun t).1 < 1) :
    InteriorMeet a b := by
  let A : C(I, ℝ × ℝ) := ⟨fun s => a.toFun s.val,
    a.continuous_toFun.comp continuous_subtype_val⟩
  let B : C(I, ℝ × ℝ) := ⟨fun t => b.toFun t.val,
    b.continuous_toFun.comp continuous_subtype_val⟩
  obtain ⟨s,t,hs0,hs1,ht0,ht1,he⟩ :=
    rectangle_crossing_interior A B ha0 ha1 hb0 hb1
      (fun s => hay s.val s.property) (fun t => hbx t.val t.property)
  exact ⟨s.val,t.val,⟨hs0,hs1⟩,⟨ht0,ht1⟩,he⟩

theorem drawing_rectangle_crosses {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (D : Drawing G) (e f : Edge G) (hne : e ≠ f)
    (ha0 : ((D.curve e).start).1 = 0)
    (ha1 : ((D.curve e).finish).1 = 1)
    (hb0 : ((D.curve f).start).2 = 0)
    (hb1 : ((D.curve f).finish).2 = 1)
    (hay : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      0 < ((D.curve e).toFun s).2 ∧ ((D.curve e).toFun s).2 < 1)
    (hbx : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < ((D.curve f).toFun t).1 ∧ ((D.curve f).toFun t).1 < 1) :
    D.Crosses e f :=
  ⟨hne, arc_rectangle_interiorMeet _ _ ha0 ha1 hb0 hb1 hay hbx⟩

end PSS.Topology

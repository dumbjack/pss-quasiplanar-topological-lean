module

public import PSS.Topology.HorizontalLuneShortcut

@[expose] public section
open unitInterval

noncomputable section
namespace PSS.Topology

theorem angle_nonneg_sin_stays {f : I → ℝ} (hf : Continuous f)
    (t₀ : I) (h₀ : 0 ≤ f t₀ ∧ f t₀ ≤ Real.pi)
    (hs : ∀ t, 0 ≤ Real.sin (f t)) :
    ∀ t, 0 ≤ f t ∧ f t ≤ Real.pi := by
  have hL : Real.sin (-(Real.pi/2)) = -1 := by rw [Real.sin_neg,Real.sin_pi_div_two]
  have hR : Real.sin (Real.pi+Real.pi/2) = -1 := by rw [add_comm,Real.sin_add_pi,Real.sin_pi_div_two]
  have h := stay_between_forbidden hf (-(Real.pi/2)) (Real.pi+Real.pi/2) t₀
    (by constructor <;> linarith [Real.pi_pos,h₀.1,h₀.2])
    (by intro t he; have hh := hs t; rw [he,hL] at hh; linarith)
    (by intro t he; have hh := hs t; rw [he,hR] at hh; linarith)
  intro t
  constructor
  · by_contra! hn
    have hh := Real.sin_pos_of_pos_of_lt_pi (x := -f t) (by linarith) (by linarith [(h t).1,Real.pi_pos])
    rw [Real.sin_neg] at hh
    linarith [hs t]
  · by_contra! hn
    have hh := Real.sin_pos_of_pos_of_lt_pi (x := f t-Real.pi) (by linarith)
      (by linarith [(h t).2,Real.pi_pos])
    rw [Real.sin_sub_pi] at hh
    linarith [hs t]

theorem angle_nonpos_sin_stays {f : I → ℝ} (hf : Continuous f)
    (t₀ : I) (h₀ : Real.pi ≤ f t₀ ∧ f t₀ ≤ 2*Real.pi)
    (hs : ∀ t, Real.sin (f t) ≤ 0) :
    ∀ t, Real.pi ≤ f t ∧ f t ≤ 2*Real.pi := by
  have h := angle_nonneg_sin_stays (f := fun t => f t - Real.pi) (by fun_prop) t₀
    (by constructor <;> linarith [h₀.1,h₀.2])
    (by intro t; rw [Real.sin_sub_pi]; linarith [hs t])
  intro t
  exact ⟨by linarith [(h t).1],by linarith [(h t).2]⟩

theorem angle_zero_sin_in_upper {x : ℝ} (hx : 0 ≤ x ∧ x ≤ Real.pi)
    (hs : Real.sin x = 0) : x = 0 ∨ x = Real.pi := by
  by_contra! hn
  have hh := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hx.1 hn.1.symm)
    (lt_of_le_of_ne hx.2 hn.2)
  linarith

theorem angle_zero_sin_in_lower {x : ℝ} (hx : Real.pi ≤ x ∧ x ≤ 2*Real.pi)
    (hs : Real.sin x = 0) : x = Real.pi ∨ x = 2*Real.pi := by
  have h := angle_zero_sin_in_upper (x := x-Real.pi)
    ⟨by linarith [hx.1],by linarith [hx.2]⟩ (by rw [Real.sin_sub_pi,hs,neg_zero])
  rcases h with h | h <;> [left; right] <;> linarith

/-- Alternating endpoints on the boundary of a closed upper half-plane
force two continuous paths to meet. This does not require a disk chart,
Jordan separation, or even simplicity of the paths. -/
theorem halfplane_alternating_paths_meet (a b : C(I, ℂ)) (x₀ x₁ x₂ x₃ : ℝ)
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (ha0 : a 0 = (x₀:ℂ)) (ha1 : a 1 = (x₂:ℂ))
    (hb0 : b 0 = (x₁:ℂ)) (hb1 : b 1 = (x₃:ℂ))
    (ha : ∀ s : I, 0 ≤ (a s).im) (hb : ∀ t : I, 0 ≤ (b t).im) :
    ∃ s t : I, a s = b t := by
  by_contra! hn
  let F : C(I × I, ℂ) := ⟨fun z => a z.1-b z.2,by fun_prop⟩
  have hnF (z : I × I) : F z ≠ 0 := sub_ne_zero.mpr (hn z.1 z.2)
  let N : I × I → ℂ := fun z => F z / (‖F z‖ : ℂ)
  have hN : Continuous N := by
    apply F.continuous.div (by fun_prop)
    intro z
    exact_mod_cast norm_ne_zero_iff.mpr (hnF z)
  have hnorm : ∀ z, ‖N z‖ = 1 := by
    intro z
    dsimp only [N]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hnF z))]
  have hmem : ∀ z, N z ∈ Submonoid.unitSphere ℂ :=
    fun z => mem_sphere_zero_iff_norm.mpr (hnorm z)
  let H : C(I × I, Circle) := ⟨fun z => ⟨N z,hmem z⟩,hN.subtype_mk hmem⟩
  obtain ⟨L,hL⟩ := square_circle_lift H
  have hF00 : F (0,0) = ((x₀-x₁:ℝ):ℂ) := by
    change a 0-b 0 = _
    rw [ha0,hb0,Complex.ofReal_sub]
  have hcarg : Complex.arg (N (0,0)) = Real.pi := by
    apply Complex.arg_eq_pi_iff.mpr
    dsimp only [N]
    rw [Complex.div_ofReal_re,Complex.div_ofReal_im,hF00,Complex.ofReal_re,Complex.ofReal_im,zero_div]
    exact ⟨div_neg_of_neg_of_pos (sub_neg.mpr h01) (norm_pos_iff.mpr (by rw [← hF00]; exact hnF (0,0))),rfl⟩
  let A : I × I → ℝ := fun z => L z-L (0,0)+Real.pi
  have hA : Continuous A := by fun_prop
  have hE (z : I × I) : Circle.exp (L z) = H z := congr_fun hL z
  have hC : Circle.exp Real.pi = H (0,0) := by
    rw [← hcarg]
    exact Circle.exp_arg (H (0,0))
  have hAN (z : I × I) : Circle.exp (A z) = H z := by
    dsimp only [A]
    rw [Circle.exp_add,Circle.exp_sub,hE,hE,hC,div_mul_cancel]
  have hre (z : I × I) : Real.cos (A z) = (F z).re / ‖F z‖ := by
    have he := congrArg (fun q : Circle => (q : ℂ).re) (hAN z)
    change (Complex.exp ((A z : ℂ) * Complex.I)).re = (N z).re at he
    rw [Complex.exp_mul_I] at he
    simpa [N,Complex.div_ofReal_re,← Complex.ofReal_cos] using he
  have him (z : I × I) : Real.sin (A z) = (F z).im / ‖F z‖ := by
    have he := congrArg (fun q : Circle => (q : ℂ).im) (hAN z)
    change (Complex.exp ((A z : ℂ) * Complex.I)).im = (N z).im at he
    rw [Complex.exp_mul_I] at he
    simpa [N,Complex.div_ofReal_im,← Complex.ofReal_sin] using he
  have hleft (t : I) : Real.sin (A (0,t)) ≤ 0 := by
    rw [him]
    apply div_nonpos_of_nonpos_of_nonneg _ (norm_nonneg _)
    change (a 0-b t).im ≤ 0
    rw [ha0,Complex.sub_im,Complex.ofReal_im]
    linarith [hb t]
  have hright (t : I) : Real.sin (A (1,t)) ≤ 0 := by
    rw [him]
    apply div_nonpos_of_nonpos_of_nonneg _ (norm_nonneg _)
    change (a 1-b t).im ≤ 0
    rw [ha1,Complex.sub_im,Complex.ofReal_im]
    linarith [hb t]
  have htop (s : I) : 0 ≤ Real.sin (A (s,1)) := by
    rw [him]
    apply div_nonneg _ (norm_nonneg _)
    change 0 ≤ (a s-b 1).im
    rw [hb1,Complex.sub_im,Complex.ofReal_im]
    linarith [ha s]
  have hbottom (s : I) : 0 ≤ Real.sin (A (s,0)) := by
    rw [him]
    apply div_nonneg _ (norm_nonneg _)
    change 0 ≤ (a s-b 0).im
    rw [hb0,Complex.sub_im,Complex.ofReal_im]
    linarith [ha s]
  have hstart : A (0,0) = Real.pi := by simp [A]
  have hleftR := angle_nonpos_sin_stays (f := fun t : I => A (0,t)) (by fun_prop)
    0 (by rw [hstart]; constructor <;> linarith [Real.pi_pos]) hleft
  have hF01 : F (0,1) = ((x₀-x₃:ℝ):ℂ) := by
    change a 0-b 1 = _
    rw [ha0,hb1,Complex.ofReal_sub]
  have hF11 : F (1,1) = ((x₂-x₃:ℝ):ℂ) := by
    change a 1-b 1 = _
    rw [ha1,hb1,Complex.ofReal_sub]
  have hF10 : F (1,0) = ((x₂-x₁:ℝ):ℂ) := by
    change a 1-b 0 = _
    rw [ha1,hb0,Complex.ofReal_sub]
  have hcornerNeg (z : I × I) (w : ℝ) (hw : w < 0) (hF : F z = (w:ℂ)) :
      Real.sin (A z) = 0 ∧ Real.cos (A z) < 0 := by
    rw [him,hre,hF,Complex.ofReal_im,Complex.ofReal_re,zero_div]
    exact ⟨rfl,div_neg_of_neg_of_pos hw (norm_pos_iff.mpr (by
      rw [← hF]; exact hnF z))⟩
  have hcornerPos (z : I × I) (w : ℝ) (hw : 0 < w) (hF : F z = (w:ℂ)) :
      Real.sin (A z) = 0 ∧ 0 < Real.cos (A z) := by
    rw [him,hre,hF,Complex.ofReal_im,Complex.ofReal_re,zero_div]
    exact ⟨rfl,div_pos hw (norm_pos_iff.mpr (by
      rw [← hF]; exact hnF z))⟩
  have h01' := hcornerNeg (0,1) (x₀-x₃) (by linarith) hF01
  have h01A : A (0,1) = Real.pi := by
    rcases angle_zero_sin_in_lower (hleftR 1) h01'.1 with h | h
    · exact h
    · rw [h,Real.cos_two_pi] at h01'
      linarith [h01'.2]
  have htopR := angle_nonneg_sin_stays (f := fun s : I => A (s,1)) (by fun_prop)
    0 (by rw [h01A]; exact ⟨Real.pi_pos.le,le_rfl⟩) htop
  have h11' := hcornerNeg (1,1) (x₂-x₃) (sub_neg.mpr h23) hF11
  have h11A : A (1,1) = Real.pi := by
    rcases angle_zero_sin_in_upper (htopR 1) h11'.1 with h | h
    · rw [h,Real.cos_zero] at h11'
      linarith [h11'.2]
    · exact h
  have hrightR := angle_nonpos_sin_stays (f := fun t : I => A (1,t)) (by fun_prop)
    1 (by rw [h11A]; constructor <;> linarith [Real.pi_pos]) hright
  have h10' := hcornerPos (1,0) (x₂-x₁) (sub_pos.mpr h12) hF10
  have h10A : A (1,0) = 2*Real.pi := by
    rcases angle_zero_sin_in_lower (hrightR 0) h10'.1 with h | h
    · rw [h,Real.cos_pi] at h10'
      linarith [h10'.2]
    · exact h
  have hbottomR := angle_nonneg_sin_stays (f := fun s : I => A (s,0)-2*Real.pi)
    (by fun_prop) 1 (by rw [h10A]; constructor <;> linarith [Real.pi_pos])
    (by intro s; rw [Real.sin_sub_two_pi]; exact hbottom s)
  have hcontra := (hbottomR 0).1
  rw [hstart] at hcontra
  linarith [Real.pi_pos]

end PSS.Topology

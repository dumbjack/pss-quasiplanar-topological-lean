module

public import PSS.Topology.SquareMiranda

@[expose] public section
open unitInterval
noncomputable section
namespace PSS.Topology

theorem angle_transfer {x c d : ℝ}
    (hc : c - Real.pi / 2 < x ∧ x < c + Real.pi / 2)
    (hd : c - Real.pi < d ∧ d < c + Real.pi)
    (hp : 0 < Real.cos (x - d)) :
    d - Real.pi / 2 < x ∧ x < d + Real.pi / 2 := by
  constructor
  · by_contra! h
    have hh := Real.cos_nonpos_of_pi_div_two_le_of_le
      (x := -(x-d)) (by linarith) (by linarith [hc.1,hd.2])
    rw [Real.cos_neg] at hh
    linarith
  · by_contra! h
    have hh := Real.cos_nonpos_of_pi_div_two_le_of_le
      (x := x-d) (by linarith) (by linarith [hc.2,hd.1])
    linarith

theorem angle_stays_centered {f : I → ℝ} (hf : Continuous f)
    (c : ℝ) (t0 : I) (h0 : c - Real.pi / 2 < f t0 ∧ f t0 < c + Real.pi / 2)
    (hp : ∀ t, 0 < Real.cos (f t - c)) :
    ∀ t, c - Real.pi / 2 < f t ∧ f t < c + Real.pi / 2 := by
  apply stay_between_forbidden hf _ _ t0 h0
  · intro t he
    have h := hp t
    rw [he, show c - Real.pi / 2 - c = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two] at h
    exact (lt_irrefl _ h)
  · intro t he
    have h := hp t
    rw [he, show c + Real.pi / 2 - c = Real.pi / 2 by ring,
      Real.cos_pi_div_two] at h
    exact (lt_irrefl _ h)

/-- Four half-plane directions whose lifted centres turn once cannot be
realized by a single continuous real angle on a square. -/
theorem rotating_halfplanes_angle_obstruction (A : I × I → ℝ)
    (hA : Continuous A) (c₀ c₁ c₂ c₃ : ℝ)
    (h01 : c₀ - Real.pi < c₁ ∧ c₁ < c₀ + Real.pi)
    (h12 : c₁ - Real.pi < c₂ ∧ c₂ < c₁ + Real.pi)
    (h23 : c₂ - Real.pi < c₃ ∧ c₃ < c₂ + Real.pi)
    (h30 : c₃ - Real.pi < c₀ + 2*Real.pi ∧ c₀ + 2*Real.pi < c₃ + Real.pi)
    (hstart : c₀ - Real.pi / 2 < A (0,0) ∧ A (0,0) < c₀ + Real.pi / 2)
    (hl : ∀ t : I, 0 < Real.cos (A (0,t) - c₀))
    (ht : ∀ s : I, 0 < Real.cos (A (s,1) - c₁))
    (hr : ∀ t : I, 0 < Real.cos (A (1,t) - c₂))
    (hb : ∀ s : I, 0 < Real.cos (A (s,0) - c₃)) : False := by
  have hL := angle_stays_centered (f := fun t : I => A (0,t)) (by fun_prop) c₀ 0 hstart hl
  have hT := angle_stays_centered (f := fun s : I => A (s,1)) (by fun_prop) c₁ 0
    (angle_transfer (hL 1) h01 (ht 0)) ht
  have hR := angle_stays_centered (f := fun t : I => A (1,t)) (by fun_prop) c₂ 1
    (angle_transfer (hT 1) h12 (hr 1)) hr
  have hB := angle_stays_centered (f := fun s : I => A (s,0)) (by fun_prop) c₃ 1
    (angle_transfer (hR 0) h23 (hb 1)) hb
  have hp : 0 < Real.cos (A (0,0) - (c₀ + 2*Real.pi)) := by
    rw [show A (0,0) - (c₀ + 2*Real.pi) = A (0,0) - c₀ + -(2*Real.pi) by ring,
      ← sub_eq_add_neg, Real.cos_sub_two_pi]
    exact hl 0
  have hh := angle_transfer (hB 0) h30 hp
  linarith [hh.1,hstart.2,Real.pi_pos]


theorem square_zero_of_rotating_halfplanes (F : C(I × I, ℂ))
    (c₀ c₁ c₂ c₃ : ℝ)
    (h01 : c₀ - Real.pi < c₁ ∧ c₁ < c₀ + Real.pi)
    (h12 : c₁ - Real.pi < c₂ ∧ c₂ < c₁ + Real.pi)
    (h23 : c₂ - Real.pi < c₃ ∧ c₃ < c₂ + Real.pi)
    (h30 : c₃ - Real.pi < c₀ + 2*Real.pi ∧ c₀ + 2*Real.pi < c₃ + Real.pi)
    (hl : ∀ t : I, 0 < (F (0,t) / (Circle.exp c₀ : ℂ)).re)
    (ht : ∀ s : I, 0 < (F (s,1) / (Circle.exp c₁ : ℂ)).re)
    (hr : ∀ t : I, 0 < (F (1,t) / (Circle.exp c₂ : ℂ)).re)
    (hb : ∀ s : I, 0 < (F (s,0) / (Circle.exp c₃ : ℂ)).re) :
    ∃ z, F z = 0 := by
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
  obtain ⟨L,hL⟩ := square_circle_lift H
  let w := H (0,0) / Circle.exp c₀
  let c := c₀ + Complex.arg (w : ℂ)
  have hc : Circle.exp c = H (0,0) := by
    dsimp only [c,w]
    rw [Circle.exp_add, Circle.exp_arg]
    rw [mul_comm, div_mul_cancel]
  let A : I × I → ℝ := fun z => L z - L (0,0) + c
  have hA : Continuous A := by fun_prop
  have hE (z : I × I) : Circle.exp (L z) = H z := congr_fun hL z
  have hAN (z : I × I) : Circle.exp (A z) = H z := by
    dsimp only [A]
    rw [Circle.exp_add, Circle.exp_sub, hE,hE,hc,div_mul_cancel]
  have hrot (z : I × I) (d : ℝ) :
      Real.cos (A z - d) = (F z / (Circle.exp d : ℂ)).re / ‖F z‖ := by
    have he := congrArg (fun q : Circle => (q : ℂ).re) (Circle.exp_sub (A z) d)
    rw [hAN] at he
    change (Complex.exp ((↑(A z - d) : ℂ) * Complex.I)).re =
      ((H z / Circle.exp d : Circle) : ℂ).re at he
    rw [Complex.exp_mul_I, Circle.coe_div] at he
    have he' : Real.cos (A z - d) = (N z / (Circle.exp d : ℂ)).re := by
      change (Complex.cos (↑(A z - d) : ℂ) + Complex.sin (↑(A z - d) : ℂ) * Complex.I).re = (N z / (Circle.exp d : ℂ)).re at he
      simpa only [Complex.add_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using he
    rw [he']
    have heq : N z / (Circle.exp d : ℂ) =
        (F z / (Circle.exp d : ℂ)) / (‖F z‖ : ℂ) := by
      dsimp only [N]
      ring
    rw [heq, Complex.div_ofReal_re]
  have hstart : c₀ - Real.pi/2 < A (0,0) ∧ A (0,0) < c₀ + Real.pi/2 := by
    have hw : 0 < (w : ℂ).re := by
      change 0 < ((H (0,0) / Circle.exp c₀ : Circle) : ℂ).re
      rw [Circle.coe_div]
      change 0 < (N (0,0) / (Circle.exp c₀ : ℂ)).re
      have heq : N (0,0) / (Circle.exp c₀ : ℂ) =
          (F (0,0) / (Circle.exp c₀ : ℂ)) / (‖F (0,0)‖ : ℂ) := by
        dsimp only [N]; ring
      rw [heq, Complex.div_ofReal_re]
      exact div_pos (hl 0) (norm_pos_iff.mpr (hn _))
    have hh := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
    have hstart' : A (0,0) = c := by simp [A]
    rw [hstart']
    dsimp only [c]
    constructor <;> linarith [hh.1,hh.2]
  apply rotating_halfplanes_angle_obstruction A hA c₀ c₁ c₂ c₃ h01 h12 h23 h30 hstart
  · intro t; rw [hrot]; exact div_pos (hl t) (norm_pos_iff.mpr (hn _))
  · intro s; rw [hrot]; exact div_pos (ht s) (norm_pos_iff.mpr (hn _))
  · intro t; rw [hrot]; exact div_pos (hr t) (norm_pos_iff.mpr (hn _))
  · intro s; rw [hrot]; exact div_pos (hb s) (norm_pos_iff.mpr (hn _))


/-- An unequal point of the closed disk is strictly behind the supporting
line through a prescribed unit-circle point. -/
theorem disk_support_strict (z : ℂ) (u : Circle)
    (hz : ‖z‖ ≤ 1) (hne : z ≠ (u : ℂ)) :
    0 < (((u : ℂ) - z) / (u : ℂ)).re := by
  let w := z / (u : ℂ)
  have hnorm : ‖w‖ ≤ 1 := by
    dsimp only [w]
    rw [norm_div, Circle.norm_coe, div_one]
    exact hz
  have hre : w.re ≤ 1 := (Complex.re_le_norm w).trans hnorm
  have hlt : w.re < 1 := by
    by_contra! h
    have he : w.re = 1 := le_antisymm hre h
    have hn : ‖w‖ = 1 := le_antisymm hnorm (he ▸ Complex.re_le_norm w)
    have hh := Complex.sq_norm_sub_sq_re w
    rw [hn,he] at hh
    have hi : w.im = 0 := by nlinarith [sq_nonneg w.im]
    have hw : w = 1 := Complex.ext (by simpa using he) (by simpa using hi)
    apply hne
    have hh' : z / (u : ℂ) = 1 := hw
    exact (div_eq_iff (Circle.coe_ne_zero u)).mp hh' |>.trans (one_mul _)
  rw [sub_div, div_self (Circle.coe_ne_zero u), Complex.sub_re, Complex.one_re]
  change 0 < 1 - w.re
  linarith

theorem circle_exp_add_pi_coe (c : ℝ) :
    (Circle.exp (c + Real.pi) : ℂ) = -(Circle.exp c : ℂ) := by
  have hp : (Circle.exp Real.pi : ℂ) = -1 := by
    rw [Circle.coe_exp, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero]
  rw [Circle.exp_add,Circle.coe_mul,hp,mul_neg_one]

theorem circle_exp_sub_pi_coe (c : ℝ) :
    (Circle.exp (c - Real.pi) : ℂ) = -(Circle.exp c : ℂ) := by
  have h := circle_exp_add_pi_coe (c - Real.pi)
  rw [show c - Real.pi + Real.pi = c by ring] at h
  have hh := congrArg Neg.neg h
  simpa only [neg_neg] using hh.symm

/-- Disk crosscut theorem: four boundary endpoints appear at strictly
increasing angles α, β, γ, δ within one turn, and each pair of opposite
endpoints is joined by a continuous path in the closed disk. -/
theorem disk_alternating_paths_meet
    (a b : C(I, ℂ)) (α β γ δ : ℝ)
    (hab : α < β) (hbc : β < γ) (hcd : γ < δ) (hda : δ < α + 2*Real.pi)
    (ha0 : a 0 = (Circle.exp α : ℂ)) (ha1 : a 1 = (Circle.exp γ : ℂ))
    (hb0 : b 0 = (Circle.exp β : ℂ)) (hb1 : b 1 = (Circle.exp δ : ℂ))
    (ha : ∀ s : I, ‖a s‖ ≤ 1) (hb : ∀ t : I, ‖b t‖ ≤ 1) :
    ∃ s t : I, a s = b t := by
  by_contra! hne
  let F : C(I × I, ℂ) := ⟨fun z => a z.1 - b z.2, by fun_prop⟩
  have hl (t : I) : 0 < (F (0,t) / (Circle.exp α : ℂ)).re := by
    change 0 < ((a 0 - b t) / (Circle.exp α : ℂ)).re
    rw [ha0]
    exact disk_support_strict (b t) (Circle.exp α) (hb t)
      (by intro h; exact hne 0 t (ha0.trans h.symm))
  have hr (t : I) : 0 < (F (1,t) / (Circle.exp γ : ℂ)).re := by
    change 0 < ((a 1 - b t) / (Circle.exp γ : ℂ)).re
    rw [ha1]
    exact disk_support_strict (b t) (Circle.exp γ) (hb t)
      (by intro h; exact hne 1 t (ha1.trans h.symm))
  have ht (s : I) : 0 < (F (s,1) / (Circle.exp (δ-Real.pi) : ℂ)).re := by
    change 0 < ((a s - b 1) / (Circle.exp (δ-Real.pi) : ℂ)).re
    rw [circle_exp_sub_pi_coe, hb1]
    rw [div_neg, ← neg_div, neg_sub]
    exact disk_support_strict (a s) (Circle.exp δ) (ha s)
      (by intro h; exact hne s 1 (h.trans hb1.symm))
  have hb' (s : I) : 0 < (F (s,0) / (Circle.exp (β+Real.pi) : ℂ)).re := by
    change 0 < ((a s - b 0) / (Circle.exp (β+Real.pi) : ℂ)).re
    rw [circle_exp_add_pi_coe,hb0]
    rw [div_neg, ← neg_div, neg_sub]
    exact disk_support_strict (a s) (Circle.exp β) (ha s)
      (by intro h; exact hne s 0 (h.trans hb0.symm))
  obtain ⟨z,hz⟩ := square_zero_of_rotating_halfplanes F α (δ-Real.pi) γ
    (β+Real.pi) (by constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith)
    (by constructor <;> linarith) hl ht hr hb'
  exact hne z.1 z.2 (sub_eq_zero.mp hz)


/-- Exponentials of two different angles within one turn are distinct. -/
theorem circle_exp_coe_ne_of_lt_turn {x y : ℝ}
    (hxy : x < y) (hyx : y < x + 2*Real.pi) :
    (Circle.exp x : ℂ) ≠ (Circle.exp y : ℂ) := by
  intro h
  have hh : Circle.exp y = Circle.exp x := Subtype.ext h.symm
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp hh
  have hp : 0 < 2*Real.pi := by positivity
  have hpos : 0 < (n : ℝ) := by
    by_contra! he
    have hm := mul_nonpos_of_nonpos_of_nonneg he hp.le
    linarith
  have hlt : (n : ℝ) < 1 := by
    by_contra! he
    have hm := mul_le_mul_of_nonneg_right he hp.le
    linarith
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hpos
  have hn1 : n < (1 : ℤ) := by exact_mod_cast hlt
  omega

/-- Standard disk crosscuts: all non-endpoint parameters lie in the open
disk. Alternating distinct endpoints force a common interior point. -/
theorem disk_alternating_crosscuts_interior
    (a b : C(I, ℂ)) (α β γ δ : ℝ)
    (hab : α < β) (hbc : β < γ) (hcd : γ < δ) (hda : δ < α + 2*Real.pi)
    (ha0 : a 0 = (Circle.exp α : ℂ)) (ha1 : a 1 = (Circle.exp γ : ℂ))
    (hb0 : b 0 = (Circle.exp β : ℂ)) (hb1 : b 1 = (Circle.exp δ : ℂ))
    (ha : ∀ s : I, ‖a s‖ ≤ 1) (hb : ∀ t : I, ‖b t‖ ≤ 1)
    (hai : ∀ s : I, 0 < (s : ℝ) → (s : ℝ) < 1 → ‖a s‖ < 1)
    (hbi : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → ‖b t‖ < 1) :
    ∃ s t : I, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧
      0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ a s = b t := by
  obtain ⟨s,t,he⟩ := disk_alternating_paths_meet a b α β γ δ hab hbc hcd hda ha0 ha1 hb0 hb1 ha hb
  have hAB := circle_exp_coe_ne_of_lt_turn hab (by linarith [Real.pi_pos,hbc,hcd,hda])
  have hAD := circle_exp_coe_ne_of_lt_turn (by linarith : α < δ) hda
  have hBC := circle_exp_coe_ne_of_lt_turn hbc (by linarith)
  have hCD := circle_exp_coe_ne_of_lt_turn hcd (by linarith)
  have hs0 : s ≠ 0 := by
    intro h; subst s
    by_cases ht0 : t = 0
    · subst t; exact hAB (ha0.symm.trans (he.trans hb0))
    by_cases ht1 : t = 1
    · subst t; exact hAD (ha0.symm.trans (he.trans hb1))
    have hti0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun h => ht0 (Subtype.ext h.symm))
    have hti1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => ht1 (Subtype.ext h))
    have hh := hbi t hti0 hti1
    rw [← he,ha0,Circle.norm_coe] at hh
    exact (lt_irrefl _ hh)
  have hs1 : s ≠ 1 := by
    intro h; subst s
    by_cases ht0 : t = 0
    · subst t; exact hBC (hb0.symm.trans (he.symm.trans ha1))
    by_cases ht1 : t = 1
    · subst t; exact hCD (ha1.symm.trans (he.trans hb1))
    have hti0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun h => ht0 (Subtype.ext h.symm))
    have hti1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => ht1 (Subtype.ext h))
    have hh := hbi t hti0 hti1
    rw [← he,ha1,Circle.norm_coe] at hh
    exact (lt_irrefl _ hh)
  have hsi0 : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (fun h => hs0 (Subtype.ext h.symm))
  have hsi1 : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun h => hs1 (Subtype.ext h))
  have ht0 : t ≠ 0 := by
    intro h; subst t
    have hh := hai s hsi0 hsi1
    rw [he,hb0,Circle.norm_coe] at hh
    exact (lt_irrefl _ hh)
  have ht1 : t ≠ 1 := by
    intro h; subst t
    have hh := hai s hsi0 hsi1
    rw [he,hb1,Circle.norm_coe] at hh
    exact (lt_irrefl _ hh)
  exact ⟨s,t,hsi0,hsi1,
    lt_of_le_of_ne t.property.1 (fun h => ht0 (Subtype.ext h.symm)),
    lt_of_le_of_ne t.property.2 (fun h => ht1 (Subtype.ext h)),he⟩


/-- Transport the disk crosscut result through an injective continuous
coordinate map on the union of the two arc traces. -/
theorem arc_disk_chart_interiorMeet (a b : Arc) (φ : Point → ℂ)
    (hφ : Continuous φ)
    (hinj : Set.InjOn φ
      (a.toFun '' Set.Icc (0 : ℝ) 1 ∪ b.toFun '' Set.Icc (0 : ℝ) 1))
    (α β γ δ : ℝ)
    (hab : α < β) (hbc : β < γ) (hcd : γ < δ) (hda : δ < α + 2*Real.pi)
    (ha0 : φ a.start = (Circle.exp α : ℂ))
    (ha1 : φ a.finish = (Circle.exp γ : ℂ))
    (hb0 : φ b.start = (Circle.exp β : ℂ))
    (hb1 : φ b.finish = (Circle.exp δ : ℂ))
    (ha : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖φ (a.toFun s)‖ ≤ 1)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖φ (b.toFun t)‖ ≤ 1)
    (hai : ∀ s : ℝ, 0 < s → s < 1 → ‖φ (a.toFun s)‖ < 1)
    (hbi : ∀ t : ℝ, 0 < t → t < 1 → ‖φ (b.toFun t)‖ < 1) :
    InteriorMeet a b := by
  let A : C(I, ℂ) := ⟨fun s => φ (a.toFun s.val),
    hφ.comp (a.continuous_toFun.comp continuous_subtype_val)⟩
  let B : C(I, ℂ) := ⟨fun t => φ (b.toFun t.val),
    hφ.comp (b.continuous_toFun.comp continuous_subtype_val)⟩
  obtain ⟨s,t,hs0,hs1,ht0,ht1,he⟩ :=
    disk_alternating_crosscuts_interior A B α β γ δ hab hbc hcd hda
      ha0 ha1 hb0 hb1 (fun s => ha s.val s.property)
      (fun t => hb t.val t.property) (fun s => hai s.val) (fun t => hbi t.val)
  exact ⟨s.val,t.val,⟨hs0,hs1⟩,⟨ht0,ht1⟩,
    hinj (Or.inl ⟨s.val,s.property,rfl⟩) (Or.inr ⟨t.val,t.property,rfl⟩) he⟩

end PSS.Topology

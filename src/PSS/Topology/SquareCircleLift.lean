module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.FundamentalGroupCircle

@[expose] public section

open unitInterval
noncomputable section
namespace PSS.Topology

/-- Any circle-valued continuous map on a parameter square admits a
continuous real-valued lift. This uses only the covering homotopy theorem. -/
theorem square_circle_lift (H : C(I × I, Circle)) :
    ∃ L : C(I × I, ℝ), Circle.exp ∘ L = H := by
  let b : C(I, Circle) := H.comp ((ContinuousMap.const I (0 : I)).prodMk (ContinuousMap.id I))
  let e : ℝ := Complex.arg (b 0 : ℂ)
  have he : b 0 = Circle.exp e := (Circle.exp_arg (b 0)).symm
  let cov := Circle.isCoveringMap_exp
  let f := cov.liftPath b e he
  have hf : ∀ a : I, H (0,a) = Circle.exp (f a) := by
    intro a
    exact (congr_fun (cov.liftPath_lifts b e he) a).symm
  exact ⟨cov.liftHomotopy H f hf, cov.liftHomotopy_lifts H f hf⟩

/-- A full turn around the circle has no contraction through loops, even
when the loop basepoint is allowed to move. -/
theorem no_free_contraction_full_turn (H : C(I × I, Circle))
    (hstart : ∀ t : I, H (0,t) = Circle.exp (2 * Real.pi * (t : ℝ)))
    (hend : ∀ t : I, H (1,t) = H (1,0))
    (hloop : ∀ s : I, H (s,0) = H (s,1)) : False := by
  let cov := Circle.isCoveringMap_exp
  let b : C(I, ℝ) := ⟨fun t => 2 * Real.pi * (t : ℝ), by fun_prop⟩
  have hb : ∀ t : I, H (0,t) = Circle.exp (b t) := hstart
  let L := cov.liftHomotopy H b hb
  have hL : ∀ s t : I, Circle.exp (L (s,t)) = H (s,t) :=
    fun s t => congr_fun (cov.liftHomotopy_lifts H b hb) (s,t)
  have hL0 : ∀ t : I, L (0,t) = b t := cov.liftHomotopy_zero H b hb
  let γ : C(I, Circle) := H.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I (0 : I)))
  let a : C(I, ℝ) := L.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I (0 : I)))
  let d : C(I, ℝ) := ⟨fun s => L (s,1) - 2 * Real.pi, by fun_prop⟩
  have ha0 : a 0 = 0 := by
    change L (0,0) = 0
    rw [hL0]
    simp [b]
  have hd0 : d 0 = 0 := by
    change L (0,1) - 2 * Real.pi = 0
    rw [hL0]
    simp [b]
  have ha : Circle.exp ∘ a = γ := by
    funext s
    exact hL s 0
  have hd : Circle.exp ∘ d = γ := by
    funext s
    change Circle.exp (L (s,1) - 2 * Real.pi) = H (s,0)
    rw [Circle.exp_sub, Circle.exp_two_pi, div_one, hL, hloop]
  have hγ : γ 0 = Circle.exp 0 := by
    change H (0,0) = Circle.exp 0
    rw [hstart]
    simp
  have eqad : a = d :=
    ((cov.eq_liftPath_iff' (γ := γ) (e := 0) hγ).mpr ⟨ha,ha0⟩).trans
    (((cov.eq_liftPath_iff' (γ := γ) (e := 0) hγ).mpr ⟨hd,hd0⟩).symm)
  have hdiff : L (1,0) = L (1,1) - 2 * Real.pi := congrArg (fun k : C(I,ℝ) => k 1) eqad
  let γ1 : C(I,Circle) := H.comp ((ContinuousMap.const I (1 : I)).prodMk (ContinuousMap.id I))
  let a1 : C(I,ℝ) := L.comp ((ContinuousMap.const I (1 : I)).prodMk (ContinuousMap.id I))
  let d1 : C(I,ℝ) := ContinuousMap.const I (L (1,0))
  have hγ1 : γ1 0 = Circle.exp (L (1,0)) := (hL 1 0).symm
  have ha1 : Circle.exp ∘ a1 = γ1 := by
    funext t
    exact hL 1 t
  have hd1 : Circle.exp ∘ d1 = γ1 := by
    funext t
    change Circle.exp (L (1,0)) = H (1,t)
    rw [hL]
    exact (hend t).symm
  have eq1 : a1 = d1 :=
    ((cov.eq_liftPath_iff' (γ := γ1) (e := L (1,0)) hγ1).mpr ⟨ha1,rfl⟩).trans
    (((cov.eq_liftPath_iff' (γ := γ1) (e := L (1,0)) hγ1).mpr ⟨hd1,rfl⟩).symm)
  have heq : L (1,1) = L (1,0) := by
    change a1 1 = d1 1
    rw [eq1]
  linarith [Real.pi_pos]

set_option maxHeartbeats 1000000 in
/-- No continuous retraction of the closed unit disk onto its boundary
can fix every boundary point. This is an unconditional planar-topology
obstruction derived from the circle covering, not a Jordan axiom. -/
theorem no_closed_disk_circle_retraction
    (F : C(Metric.closedBall (0 : ℂ) 1, Circle))
    (hfix : ∀ z : Circle, F ⟨(z : ℂ), by
      simpa [Metric.mem_closedBall, dist_zero_right] using (le_of_eq z.norm_coe)⟩ = z) :
    False := by
  let rad : I × I → ℂ := fun st =>
    (1 - (st.1 : ℝ)) • (Circle.exp (2 * Real.pi * (st.2 : ℝ)) : ℂ)
  have hrad : Continuous rad := by
    dsimp [rad]
    fun_prop
  have hmem : ∀ st : I × I, rad st ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro st
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(1 - (st.1 : ℝ)) • (Circle.exp (2 * Real.pi * (st.2 : ℝ)) : ℂ)‖ ≤ 1
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr st.1.property.2)]
    linarith [st.1.property.1]
  let K : C(I × I, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun st => ⟨rad st, hmem st⟩, hrad.subtype_mk _⟩
  let H := F.comp K
  have hz : ((0 : I) : ℝ) = 0 := rfl
  have ho : ((1 : I) : ℝ) = 1 := rfl
  apply no_free_contraction_full_turn H
  · intro t
    have h : K (0,t) = ⟨(Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ), by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_eq (Circle.norm_coe _)⟩ := by
      apply Subtype.ext
      change (1 - ((0 : I) : ℝ)) • (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) = _
      simp only [hz, sub_zero, one_smul]
    change F (K (0,t)) = _
    rw [h]
    exact hfix _
  · intro t
    change F (K (1,t)) = F (K (1,0))
    apply congrArg (fun z => F z)
    apply Subtype.ext
    change (1 - ((1 : I) : ℝ)) • (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) = (1 - ((1 : I) : ℝ)) • (Circle.exp (2 * Real.pi * ((0 : I) : ℝ)) : ℂ)
    simp only [ho, sub_self, zero_smul]
  · intro s
    change F (K (s,0)) = F (K (s,1))
    apply congrArg (fun z => F z)
    apply Subtype.ext
    change (1 - (s : ℝ)) • (Circle.exp (2 * Real.pi * ((0 : I) : ℝ)) : ℂ) = (1 - (s : ℝ)) • (Circle.exp (2 * Real.pi * ((1 : I) : ℝ)) : ℂ)
    simp only [hz, ho, mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi]

end PSS.Topology

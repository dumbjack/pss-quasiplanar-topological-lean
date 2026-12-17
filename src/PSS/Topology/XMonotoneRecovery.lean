module

public import PSS.Topology.Basic
public import PSS.Topology.ErdosSzekeres
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

noncomputable section
namespace PSS.Topology

/-- Reconstructed restricted common-coordinate model. No assertion of an
arbitrary drawing admitting such a coordinate is made. -/
structure XMonotoneDrawingRecovery {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (D : Drawing G) : Prop where
  xCoord_eq_param : ∀ e t, ((D.curve e).toFun t).1 = t

theorem crosses_of_reversed_endpoint_order_recovery
    {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    (D : Drawing G) (M : XMonotoneDrawingRecovery D)
    (e f : Edge G) (hne : e ≠ f)
    (hleft : ((D.curve e).start).2 < ((D.curve f).start).2)
    (hright : ((D.curve f).finish).2 < ((D.curve e).finish).2) :
    D.Crosses e f := by
  let gap : ℝ → ℝ := fun t =>
    ((D.curve e).toFun t).2 - ((D.curve f).toFun t).2
  have hcont : Continuous gap := by
    dsimp [gap]
    exact (continuous_snd.comp (D.curve e).continuous_toFun).sub
      (continuous_snd.comp (D.curve f).continuous_toFun)
  have h0 : gap 0 < 0 := by
    dsimp [gap]
    simpa [Arc.start] using hleft
  have h1 : 0 < gap 1 := by
    dsimp [gap]
    simpa [Arc.finish] using hright
  have hz : 0 ∈ Set.Icc (gap 0) (gap 1) :=
    ⟨le_of_lt h0, le_of_lt h1⟩
  have hmem : 0 ∈ gap '' Set.Icc (0 : ℝ) 1 :=
    (intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
      hcont.continuousOn) hz
  obtain ⟨t, ht, hzero⟩ := hmem
  have ht0ne : t ≠ 0 := by
    intro ht0
    subst t
    dsimp [gap] at hzero
    linarith
  have ht1ne : t ≠ 1 := by
    intro ht1
    subst t
    dsimp [gap] at hzero
    linarith
  have htint : IsInteriorParam t := by
    constructor
    · exact lt_of_le_of_ne ht.1 (Ne.symm ht0ne)
    · exact lt_of_le_of_ne ht.2 ht1ne
  have hfst : ((D.curve e).toFun t).1 = ((D.curve f).toFun t).1 := by
    rw [M.xCoord_eq_param e t, M.xCoord_eq_param f t]
  have hsnd : ((D.curve e).toFun t).2 = ((D.curve f).toFun t).2 := by
    exact sub_eq_zero.mp (by simpa [gap] using hzero)
  exact ⟨hne, ⟨t, t, htint, htint, Prod.ext hfst hsnd⟩⟩

noncomputable def finiteOrderRankRecovery {α : Type*} [Fintype α]
    (coord : α → ℝ) (a : α) : ℕ := by
  classical
  exact (Finset.univ.filter fun b => coord b < coord a).card

theorem finiteOrderRankRecovery_lt_of_lt {α : Type*} [Fintype α]
    (coord : α → ℝ) {a b : α} (h : coord a < coord b) :
    finiteOrderRankRecovery coord a < finiteOrderRankRecovery coord b := by
  classical
  let A : Finset α := Finset.univ.filter fun x => coord x < coord a
  let B : Finset α := Finset.univ.filter fun x => coord x < coord b
  have hsubset : A ⊆ B := by
    intro x hx
    have hx' : coord x < coord a := by simpa [A] using hx
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_trans hx' h
  have hne : A ≠ B := by
    intro heq
    have haB : a ∈ B := by simp [B, h]
    have haA : a ∉ A := by simp [A]
    exact haA (heq ▸ haB)
  have hss : A ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, hne⟩
  simpa [finiteOrderRankRecovery, A, B] using Finset.card_lt_card hss

theorem finiteOrderRankRecovery_injective {α : Type*} [Fintype α]
    (coord : α → ℝ) (hinj : Function.Injective coord) :
    Function.Injective (finiteOrderRankRecovery coord) := by
  intro a b h
  by_contra hab
  have hval : coord a ≠ coord b := fun heq => hab (hinj heq)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hr := finiteOrderRankRecovery_lt_of_lt coord hlt
    omega
  · have hr := finiteOrderRankRecovery_lt_of_lt coord hgt
    omega

theorem finiteOrderRankRecovery_lt_iff {α : Type*} [Fintype α]
    (coord : α → ℝ) (hinj : Function.Injective coord)
    {a b : α} :
    finiteOrderRankRecovery coord a < finiteOrderRankRecovery coord b ↔ coord a < coord b := by
  constructor
  · intro hr
    by_contra hnot
    have hne : coord a ≠ coord b := by
      intro heq
      have hab : a = b := hinj heq
      subst b
      exact (lt_irrefl _) hr
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot hlt
    · have hr' := finiteOrderRankRecovery_lt_of_lt coord hgt
      omega
  · exact finiteOrderRankRecovery_lt_of_lt coord

noncomputable def xMonotoneTwoOrderSystemRecovery
    {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} (D : Drawing G)
    (M : XMonotoneDrawingRecovery D)
    (hStart : Function.Injective fun e : Edge G => ((D.curve e).start).2)
    (hFinish : Function.Injective fun e : Edge G => ((D.curve e).finish).2) :
    TwoOrderCrossingSystem D (Edge G) where
  leftRank := finiteOrderRankRecovery (fun e : Edge G => ((D.curve e).start).2)
  rightRank := finiteOrderRankRecovery (fun e : Edge G => ((D.curve e).finish).2)
  leftRank_injective := finiteOrderRankRecovery_injective _ hStart
  rightRank_injective := finiteOrderRankRecovery_injective _ hFinish
  edge := id
  order_swap_cross := by
    intro e f hleft hright
    have hleft' : ((D.curve e).start).2 < ((D.curve f).start).2 :=
      (finiteOrderRankRecovery_lt_iff _ hStart).mp hleft
    have hright' : ((D.curve f).finish).2 < ((D.curve e).finish).2 :=
      (finiteOrderRankRecovery_lt_iff _ hFinish).mp hright
    have hne : e ≠ f := by
      intro heq
      subst f
      exact (lt_irrefl _) hleft'
    exact crosses_of_reversed_endpoint_order_recovery D M e f hne hleft' hright'

noncomputable def xMonotoneESDecompositionRecovery
    {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} (D : Drawing G)
    (M : XMonotoneDrawingRecovery D)
    (hStart : Function.Injective fun e : Edge G => ((D.curve e).start).2)
    (hFinish : Function.Injective fun e : Edge G => ((D.curve e).finish).2)
    {k : ℕ} (hk : 1 ≤ k) (hQ : D.IsKQuasiplanar k) :
    (xMonotoneTwoOrderSystemRecovery D M hStart hFinish).ESDecomposition k :=
  (xMonotoneTwoOrderSystemRecovery D M hStart hFinish).naturalESDecomposition_of_quasiplanar hk hQ

end PSS.Topology

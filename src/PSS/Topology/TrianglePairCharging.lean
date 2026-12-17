module

public import PSS.Topology.SuccessorRankMonotonicity
public import PSS.Topology.Charging
public import Mathlib.Data.Fintype.Sum

@[expose] public section

noncomputable section
namespace PSS.Topology
open TwoOrderCrossingSystem

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}
variable {D : Drawing G} {α β : Type*} [Fintype α] [Fintype β]

theorem rank_eq_of_order_equiv
    (S : TwoOrderCrossingSystem D α) (T : TwoOrderCrossingSystem D β)
    (e : α ≃ β)
    (hL : ∀ a b, S.leftRank a < S.leftRank b ↔ T.leftRank (e a) < T.leftRank (e b))
    (hR : ∀ a b, S.rightRank a < S.rightRank b ↔ T.rightRank (e a) < T.rightRank (e b))
    (x : α) : S.naturalRank x = T.naturalRank (e x) := by
  apply le_antisymm
  · obtain ⟨f,hf,he,hchain⟩ := S.decreasingSequence_of_rank_ge
      (S.naturalRank x - 1) x (by have hp := S.rank_positive x; omega)
    have hseq : T.HasDecreasingSequenceEndingAt (S.naturalRank x - 1) (e x) :=
      ⟨e ∘ f,e.injective.comp hf,congrArg e he,
        fun i j hij => ⟨(hL _ _).mp (hchain i j hij).1,(hR _ _).mp (hchain i j hij).2⟩⟩
    have hle := T.rank_ge_of_chain_recovery _ _ hseq
    omega
  · obtain ⟨f,hf,he,hchain⟩ := T.decreasingSequence_of_rank_ge
      (T.naturalRank (e x) - 1) (e x) (by have hp := T.rank_positive (e x); omega)
    have hseq : S.HasDecreasingSequenceEndingAt (T.naturalRank (e x) - 1) x := by
      refine ⟨e.symm ∘ f,e.symm.injective.comp hf,?_,?_⟩
      · simp [Function.comp_def,he]
      · intro i j hij
        have hh := hchain i j hij
        exact ⟨(hL _ _).mpr (by simpa using hh.1),(hR _ _).mpr (by simpa using hh.2)⟩
    have hle := S.rank_ge_of_chain_recovery _ _ hseq
    omega

theorem successor_iff_of_order_equiv
    (S : TwoOrderCrossingSystem D α) (T : TwoOrderCrossingSystem D β)
    (e : α ≃ β)
    (hL : ∀ a b, S.leftRank a < S.leftRank b ↔ T.leftRank (e a) < T.leftRank (e b))
    (hR : ∀ a b, S.rightRank a < S.rightRank b ↔ T.rightRank (e a) < T.rightRank (e b))
    (x y : α) : S.IsSuccessorRecovery x y ↔ T.IsSuccessorRecovery (e x) (e y) := by
  have hr := rank_eq_of_order_equiv S T e hL hR
  constructor
  · intro h
    refine ⟨(hr x).symm.trans (h.1.trans (hr y)),(hL _ _).mp h.2.1,?_⟩
    intro z hz h1 h2
    have hzr : S.naturalRank (e.symm z) = S.naturalRank x := by
      rw [hr,hr,e.apply_symm_apply]
      exact hz
    exact h.2.2 (e.symm z) hzr ((hL _ _).mpr (by simpa using h1))
      ((hL _ _).mpr (by simpa using h2))
  · intro h
    refine ⟨(hr x).trans (h.1.trans (hr y).symm),(hL _ _).mpr h.2.1,?_⟩
    intro z hz h1 h2
    exact h.2.2 (e z) ((hr z).symm.trans (hz.trans (hr x))) ((hL _ _).mp h1) ((hL _ _).mp h2)

def SuccessorCurve (S : TwoOrderCrossingSystem D α) (x : α) (c : Edge G) : Prop :=
  ∃ y, S.IsSuccessorRecovery x y ∧ S.edge y = c

/-- A genuine common subset of the two side-event systems, with the
order-preserving identifications that must come from the triangle geometry. -/
structure SidePairData (S : TwoOrderCrossingSystem D α)
    (T : TwoOrderCrossingSystem D β) where
  F : Finset α
  H : Finset β
  equiv : {x // x ∈ F} ≃ {y // y ∈ H}
  left_iff : ∀ a b, S.leftRank a.1 < S.leftRank b.1 ↔
    T.leftRank (equiv a).1 < T.leftRank (equiv b).1
  right_iff : ∀ a b, S.rightRank a.1 < S.rightRank b.1 ↔
    T.rightRank (equiv a).1 < T.rightRank (equiv b).1
  edge_eq : ∀ a, S.edge a.1 = T.edge (equiv a).1

namespace SidePairData
variable {S : TwoOrderCrossingSystem D α} {T : TwoOrderCrossingSystem D β}

def Switch (P : SidePairData S T) (x : {x // x ∈ P.F}) : Prop :=
  ∃ c, ¬ (SuccessorCurve S x.1 c ↔ SuccessorCurve T (P.equiv x).1 c)

noncomputable instance instFintypeSwitch (P : SidePairData S T) :
    Fintype {x : {x // x ∈ P.F} // P.Switch x} := Fintype.ofFinite _

theorem common_successorCurve_iff (P : SidePairData S T)
    (x : {x // x ∈ P.F}) (c : Edge G) :
    SuccessorCurve (S.restrictRecovery P.F) x c ↔
    SuccessorCurve (T.restrictRecovery P.H) (P.equiv x) c := by
  have hs := successor_iff_of_order_equiv (S.restrictRecovery P.F)
    (T.restrictRecovery P.H) P.equiv P.left_iff P.right_iff
  constructor
  · rintro ⟨y,hy,hc⟩
    exact ⟨P.equiv y,(hs x y).mp hy,(P.edge_eq y).symm.trans hc⟩
  · rintro ⟨y,hy,hc⟩
    refine ⟨P.equiv.symm y,(hs x _).mpr (by simpa using hy),?_⟩
    change T.edge y.1 = c at hc
    exact (P.edge_eq (P.equiv.symm y)).trans (by simpa only [Equiv.apply_symm_apply] using hc)

theorem successorCurve_iff_restrict_of_stable (U : TwoOrderCrossingSystem D α)
    (F : Finset α) (x : {x // x ∈ F}) (hn : ¬ U.SuccessorChanged F x)
    (c : Edge G) :
    SuccessorCurve U x.1 c ↔ SuccessorCurve (U.restrictRecovery F) x c := by
  have h (y : α) : U.IsSuccessorRecovery x.1 y ↔ U.RestrictedSuccessor F x y := by
    by_contra he
    exact hn ⟨y,he⟩
  constructor
  · rintro ⟨y,hy,hc⟩
    obtain ⟨hm,hs⟩ := (h y).mp hy
    exact ⟨⟨y,hm⟩,hs,hc⟩
  · rintro ⟨y,hy,hc⟩
    exact ⟨y.1,(h y.1).mpr ⟨y.2,hy⟩,hc⟩

theorem switch_implies_change (P : SidePairData S T) (x : {x // x ∈ P.F})
    (h : P.Switch x) :
    S.SuccessorChanged P.F x ∨ T.SuccessorChanged P.H (P.equiv x) := by
  by_contra! hn
  obtain ⟨c,hc⟩ := h
  apply hc
  exact (successorCurve_iff_restrict_of_stable S P.F x hn.1 c).trans
    ((P.common_successorCurve_iff x c).trans
      (successorCurve_iff_restrict_of_stable T P.H (P.equiv x) hn.2 c).symm)

theorem card_switch_le_sum (P : SidePairData S T) :
    Fintype.card {x : {x // x ∈ P.F} // P.Switch x} ≤
      Fintype.card {x : {x // x ∈ P.F} // S.SuccessorChanged P.F x} +
      Fintype.card {y : {y // y ∈ P.H} // T.SuccessorChanged P.H y} := by
  classical
  let f : {x : {x // x ∈ P.F} // P.Switch x} →
      {x : {x // x ∈ P.F} // S.SuccessorChanged P.F x} ⊕
      {y : {y // y ∈ P.H} // T.SuccessorChanged P.H y} :=
    fun x => if h : S.SuccessorChanged P.F x.1 then Sum.inl ⟨x.1,h⟩
      else Sum.inr ⟨P.equiv x.1,(P.switch_implies_change x.1 x.2).resolve_left h⟩
  have hi : Function.Injective f := by
    intro x y he
    by_cases hx : S.SuccessorChanged P.F x.1 <;>
      by_cases hy : S.SuccessorChanged P.F y.1
    · simp [f,hx,hy] at he
      exact Subtype.ext he
    · simp [f,hx,hy] at he
    · simp [f,hx,hy] at he
    · simp [f,hx,hy] at he
      exact Subtype.ext he
  simpa using Fintype.card_le_of_injective f hi

theorem card_switch_caseA (P : SidePairData S T)
    (hF : ∀ x ∈ P.F, ∀ y, S.leftRank y < S.leftRank x → y ∈ P.F)
    (hH : ∀ x ∈ P.H, ∀ y, T.rightRank y < T.rightRank x → y ∈ P.H)
    {k : ℕ} (hk : 2 ≤ k) (hQ : D.IsKQuasiplanar k) :
    Fintype.card {x : {x // x ∈ P.F} // P.Switch x} ≤ k^2 := by
  have h1 := S.leftInitial_card_successorChanged P.F hF hk (S.no_decreasing_sequence_of_quasiplanar hQ)
  have h2 := T.lowerRight_card_successorChanged P.H hH hk (T.no_decreasing_sequence_of_quasiplanar hQ)
  have h3 := P.card_switch_le_sum
  have h4 : (k-1) + (k-1)^2 ≤ k^2 := by
    have he : k-1+1=k := by omega
    calc
      (k-1)+(k-1)^2 = (k-1)*k := by calc
        (k-1)+(k-1)^2 = (k-1)*(k-1+1) := by ring
        _ = (k-1)*k := by rw [he]
      _ ≤ k*k := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = k^2 := by ring
  omega

theorem card_switch_caseB (P : SidePairData S T)
    (hF : ∀ x ∈ P.F, ∀ y, S.leftRank x < S.leftRank y → y ∈ P.F)
    (hH : ∀ x ∈ P.H, ∀ y, y ∉ P.H → T.rightRank y < T.rightRank x)
    {k : ℕ} (hk : 2 ≤ k) (hQ : D.IsKQuasiplanar k) :
    Fintype.card {x : {x // x ∈ P.F} // P.Switch x} ≤ k^2 := by
  have h1 := S.leftFinal_card_successorChanged P.F hF hk (S.no_decreasing_sequence_of_quasiplanar hQ)
  haveI : IsEmpty {y : {y // y ∈ P.H} // T.SuccessorChanged P.H y} :=
    ⟨fun y => T.upperRight_no_successorChanged P.H hH y.1 y.2⟩
  have h2 := P.card_switch_le_sum
  have hz : Fintype.card {y : {y // y ∈ P.H} // T.SuccessorChanged P.H y} = 0 := Fintype.card_of_isEmpty
  rw [hz,add_zero] at h2
  exact h2.trans (h1.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _))

end SidePairData

/-- A side-pair falls in one of the two configurations of Lemma 2.6.
The geometry must establish which configuration applies. -/
def SidePairData.PaperPairCondition {S : TwoOrderCrossingSystem D α}
    {T : TwoOrderCrossingSystem D β} (P : SidePairData S T) : Prop :=
  ((∀ x ∈ P.F, ∀ y, S.leftRank y < S.leftRank x → y ∈ P.F) ∧
   (∀ x ∈ P.H, ∀ y, T.rightRank y < T.rightRank x → y ∈ P.H)) ∨
  ((∀ x ∈ P.F, ∀ y, S.leftRank x < S.leftRank y → y ∈ P.F) ∧
   (∀ x ∈ P.H, ∀ y, y ∉ P.H → T.rightRank y < T.rightRank x))

theorem SidePairData.card_switch_paperPair {S : TwoOrderCrossingSystem D α}
    {T : TwoOrderCrossingSystem D β} (P : SidePairData S T)
    (hp : P.PaperPairCondition) {k : ℕ} (hk : 2 ≤ k) (hQ : D.IsKQuasiplanar k) :
    Fintype.card {x : {x // x ∈ P.F} // P.Switch x} ≤ k^2 := by
  rcases hp with ⟨hF,hH⟩ | ⟨hF,hH⟩
  · exact P.card_switch_caseA hF hH hk hQ
  · exact P.card_switch_caseB hF hH hk hQ

/-- The six side-pair event families of a single triangle. -/
theorem six_pair_card_le {X : Fin 6 → Type*} [∀ i, Fintype (X i)]
    (k : ℕ) (h : ∀ i, Fintype.card (X i) ≤ k^2) :
    Fintype.card (Σ i, X i) ≤ 6*k^2 := by
  classical
  rw [Fintype.card_sigma]
  calc
    ∑ i : Fin 6, Fintype.card (X i) ≤ ∑ _i : Fin 6, k^2 :=
      Finset.sum_le_sum (fun i _ => h i)
    _ = 6*k^2 := by simp

end PSS.Topology

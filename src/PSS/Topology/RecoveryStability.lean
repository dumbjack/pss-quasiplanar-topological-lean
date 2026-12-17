module

public import PSS.Topology.ErdosSzekeres

@[expose] public section

noncomputable section
namespace PSS.Topology.TwoOrderCrossingSystem

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}
variable {D : Drawing G} {α : Type*} [Fintype α]

/-- A subset closed under inversion predecessors. -/
def PredClosed (S : TwoOrderCrossingSystem D α) (F : Finset α) : Prop :=
  ∀ x ∈ F, ∀ y, S.leftRank y < S.leftRank x →
    S.rightRank x < S.rightRank y → y ∈ F

/-- Restrict an event system without changing its ranks. -/
def restrictRecovery (S : TwoOrderCrossingSystem D α) (F : Finset α) :
    TwoOrderCrossingSystem D {x // x ∈ F} where
  leftRank := fun x => S.leftRank x.1
  rightRank := fun x => S.rightRank x.1
  leftRank_injective := fun _ _ h => Subtype.ext (S.leftRank_injective h)
  rightRank_injective := fun _ _ h => Subtype.ext (S.rightRank_injective h)
  edge := fun x => S.edge x.1
  order_swap_cross := fun a b hl hr => S.order_swap_cross a.1 b.1 hl hr

theorem rank_ge_of_chain_recovery (S : TwoOrderCrossingSystem D α) :
    ∀ k (x : α), S.HasDecreasingSequenceEndingAt k x →
      k + 1 ≤ S.naturalRank x := by
  intro k
  induction k with
  | zero =>
      intro x _
      rw [naturalRank_eq_succ_sup]
      exact Nat.succ_le_succ (Nat.zero_le _)
  | succ k ih =>
      intro x hseq
      rcases hseq with ⟨f, hf, hlast, hchain⟩
      let y : α := f ((Fin.last k).castSucc)
      have hprefix : S.HasDecreasingSequenceEndingAt k y := by
        refine ⟨fun i => f i.castSucc, ?_, ?_, ?_⟩
        · intro i j hij
          have hcast : i.castSucc = j.castSucc := hf (by simpa using hij)
          exact Fin.ext (by simpa using congrArg Fin.val hcast)
        · simp [y]
        · intro i j hij
          exact hchain i.castSucc j.castSucc (by simpa using hij)
      have hlastPair := hchain ((Fin.last k).castSucc) (Fin.last (k + 1)) (by simp)
      have hleft : S.leftRank y < S.leftRank x := by
        simpa [y, hlast] using hlastPair.1
      have hright : S.rightRank x < S.rightRank y := by
        simpa [y, hlast] using hlastPair.2
      have hrankY := ih y hprefix
      have hrankXY := S.naturalRank_increases_on_inversion hleft hright
      omega

theorem chain_to_ambient_recovery (S : TwoOrderCrossingSystem D α)
    (F : Finset α) {k : ℕ} {x : α} (hx : x ∈ F)
    (hseq : (S.restrictRecovery F).HasDecreasingSequenceEndingAt k ⟨x, hx⟩) :
    S.HasDecreasingSequenceEndingAt k x := by
  rcases hseq with ⟨f, hf, hlast, hchain⟩
  refine ⟨fun i => (f i).1, ?_, ?_, ?_⟩
  · intro i j hij
    exact hf (Subtype.ext hij)
  · exact congrArg Subtype.val hlast
  · intro i j hij
    exact hchain i j hij

theorem chain_to_restrict_of_predClosed (S : TwoOrderCrossingSystem D α)
    (F : Finset α) (hclosed : S.PredClosed F)
    {k : ℕ} {x : α} (hx : x ∈ F)
    (hseq : S.HasDecreasingSequenceEndingAt k x) :
    (S.restrictRecovery F).HasDecreasingSequenceEndingAt k ⟨x, hx⟩ := by
  rcases hseq with ⟨f, hf, hlast, hchain⟩
  have hfF : ∀ i, f i ∈ F := by
    intro i
    by_cases hi : i = Fin.last k
    · subst i
      simpa [hlast] using hx
    · have hiLt : i.val < k := by
        have hiBound : i.val < k + 1 := i.isLt
        have hiNe : i.val ≠ k := by
          intro hval
          exact hi (Fin.ext hval)
        omega
      have hdec := hchain i (Fin.last k) hiLt
      exact hclosed x hx (f i) (by simpa [hlast] using hdec.1)
        (by simpa [hlast] using hdec.2)
  refine ⟨fun i => ⟨f i, hfF i⟩, ?_, ?_, ?_⟩
  · intro i j hij
    exact hf (congrArg Subtype.val hij)
  · exact Subtype.ext hlast
  · intro i j hij
    exact hchain i j hij

theorem naturalRank_restrict_eq_of_predClosed
    (S : TwoOrderCrossingSystem D α) (F : Finset α)
    (hclosed : S.PredClosed F) {x : α} (hx : x ∈ F) :
    (S.restrictRecovery F).naturalRank ⟨x, hx⟩ = S.naturalRank x := by
  let T := S.restrictRecovery F
  apply Nat.le_antisymm
  · by_contra h
    change ¬ (S.restrictRecovery F).naturalRank ⟨x, hx⟩ ≤ S.naturalRank x at h
    have hge : S.naturalRank x + 1 ≤ T.naturalRank ⟨x, hx⟩ := by
      change S.naturalRank x + 1 ≤ (S.restrictRecovery F).naturalRank ⟨x, hx⟩
      omega
    have hseq := T.decreasingSequence_of_rank_ge (S.naturalRank x) ⟨x, hx⟩ hge
    have hr := S.rank_ge_of_chain_recovery (S.naturalRank x) x
      (S.chain_to_ambient_recovery F hx hseq)
    omega
  · by_contra h
    change ¬ S.naturalRank x ≤ (S.restrictRecovery F).naturalRank ⟨x, hx⟩ at h
    have hge : T.naturalRank ⟨x, hx⟩ + 1 ≤ S.naturalRank x := by
      change (S.restrictRecovery F).naturalRank ⟨x, hx⟩ + 1 ≤ S.naturalRank x
      omega
    have hseq := S.decreasingSequence_of_rank_ge (T.naturalRank ⟨x, hx⟩) x hge
    have hr := T.rank_ge_of_chain_recovery (T.naturalRank ⟨x, hx⟩) ⟨x, hx⟩
      (S.chain_to_restrict_of_predClosed F hclosed hx hseq)
    change T.naturalRank ⟨x, hx⟩ + 1 ≤ T.naturalRank ⟨x, hx⟩ at hr
    omega

theorem predClosed_of_leftInitial (S : TwoOrderCrossingSystem D α) (F : Finset α)
    (h : ∀ x ∈ F, ∀ y, S.leftRank y < S.leftRank x → y ∈ F) : S.PredClosed F := by
  intro x hx y hl _
  exact h x hx y hl

theorem predClosed_of_rightUpper (S : TwoOrderCrossingSystem D α) (F : Finset α)
    (h : ∀ x ∈ F, ∀ y, y ∉ F → S.rightRank y < S.rightRank x) : S.PredClosed F := by
  intro x hx y _ hr
  by_contra hy
  exact lt_asymm hr (h x hx y hy)

def IsSuccessorRecovery (S : TwoOrderCrossingSystem D α) (x y : α) : Prop :=
  S.naturalRank x = S.naturalRank y ∧ S.leftRank x < S.leftRank y ∧
  ∀ z, S.naturalRank z = S.naturalRank x →
    S.leftRank x < S.leftRank z → S.leftRank z < S.leftRank y → False

theorem successor_restrict_iff_leftInitial_recovery
    (S : TwoOrderCrossingSystem D α) (F : Finset α)
    (h : ∀ x ∈ F, ∀ y, S.leftRank y < S.leftRank x → y ∈ F)
    {x y : α} (hx : x ∈ F) (hy : y ∈ F) :
    (S.restrictRecovery F).IsSuccessorRecovery ⟨x, hx⟩ ⟨y, hy⟩ ↔
      S.IsSuccessorRecovery x y := by
  let T := S.restrictRecovery F
  have hr (z : α) (hz : z ∈ F) : T.naturalRank ⟨z,hz⟩ = S.naturalRank z :=
    S.naturalRank_restrict_eq_of_predClosed F (S.predClosed_of_leftInitial F h) hz
  constructor
  · rintro ⟨heq, hl, hb⟩
    refine ⟨(hr x hx).symm.trans (heq.trans (hr y hy)), hl, ?_⟩
    intro z hz hxl hzy
    have hzF := h y hy z hzy
    exact hb ⟨z,hzF⟩ ((hr z hzF).trans (hz.trans (hr x hx).symm)) hxl hzy
  · rintro ⟨heq, hl, hb⟩
    refine ⟨(hr x hx).trans (heq.trans (hr y hy).symm), hl, ?_⟩
    intro z hz hxl hzy
    exact hb z.1 ((hr z.1 z.2).symm.trans (hz.trans (hr x hx))) hxl hzy

def successorGainsRecovery (S : TwoOrderCrossingSystem D α) (F : Finset α) : Finset α := by
  classical
  exact F.filter fun x => ∃ y, y ∉ F ∧ S.IsSuccessorRecovery x y

theorem naturalRank_injective_on_gains_recovery
    (S : TwoOrderCrossingSystem D α) (F : Finset α)
    (h : ∀ x ∈ F, ∀ y, S.leftRank y < S.leftRank x → y ∈ F) :
    Function.Injective (fun x : {x // x ∈ S.successorGainsRecovery F} => S.naturalRank x.1) := by
  classical
  intro a b hRank
  have ha : a.1 ∈ F ∧ ∃ z, z ∉ F ∧ S.IsSuccessorRecovery a.1 z := by
    simpa [successorGainsRecovery] using a.2
  have hb : b.1 ∈ F ∧ ∃ z, z ∉ F ∧ S.IsSuccessorRecovery b.1 z := by
    simpa [successorGainsRecovery] using b.2
  have outside_after : ∀ x ∈ F, ∀ z ∉ F, S.leftRank x < S.leftRank z := by
    intro x hx z hz
    by_contra hn
    have hle : S.leftRank z ≤ S.leftRank x := le_of_not_gt hn
    by_cases heq : S.leftRank z = S.leftRank x
    · have hzx : x = z := S.leftRank_injective heq.symm
      exact hz (hzx ▸ hx)
    · exact hz (h x hx z (by omega))
  by_contra hab
  have hne : S.leftRank a.1 ≠ S.leftRank b.1 :=
    fun heq => hab (Subtype.ext (S.leftRank_injective heq))
  rcases lt_or_gt_of_ne hne with hl | hl
  · obtain ⟨z,hz,haz⟩ := ha.2
    exact haz.2.2 b.1 hRank.symm hl (outside_after b.1 hb.1 z hz)
  · obtain ⟨z,hz,hbz⟩ := hb.2
    exact hbz.2.2 a.1 hRank hl (outside_after a.1 ha.1 z hz)

theorem card_successorGains_le_recovery
    (S : TwoOrderCrossingSystem D α) (F : Finset α)
    (h : ∀ x ∈ F, ∀ y, S.leftRank y < S.leftRank x → y ∈ F)
    {k : ℕ} (hk : 2 ≤ k) (hno : ¬ S.HasDecreasingSequence k) :
    (S.successorGainsRecovery F).card ≤ k - 1 := by
  classical
  let A := S.successorGainsRecovery F
  let rankFin : {x // x ∈ A} → Fin (k - 1) := fun x =>
    ⟨S.naturalRank x.1 - 1, by
      have hrank := S.naturalRank_lt_of_no_decreasingSequence (by omega) hno x.1
      have hpos : 0 < S.naturalRank x.1 := by simp [naturalRank, rankTable]
      omega⟩
  have hinj : Function.Injective rankFin := by
    intro x y heq
    have hsub : S.naturalRank x.1 - 1 = S.naturalRank y.1 - 1 := congrArg Fin.val heq
    have hxpos : 0 < S.naturalRank x.1 := by simp [naturalRank, rankTable]
    have hypos : 0 < S.naturalRank y.1 := by simp [naturalRank, rankTable]
    have hNat : S.naturalRank x.1 = S.naturalRank y.1 := by omega
    exact S.naturalRank_injective_on_gains_recovery F h hNat
  have hcard := Fintype.card_le_of_injective rankFin hinj
  simpa [A] using hcard

end PSS.Topology.TwoOrderCrossingSystem

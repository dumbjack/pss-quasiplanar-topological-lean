module

public import PSS.Topology.RecoveryStability
public import PSS.Topology.WalkOrderBridge

@[expose] public section

noncomputable section
namespace PSS.Topology.TwoOrderCrossingSystem

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}
variable {D : Drawing G} {α : Type*} [Fintype α]

theorem rank_positive (S : TwoOrderCrossingSystem D α) (x : α) :
    0 < S.naturalRank x := by
  rw [S.naturalRank_eq_succ_sup]
  exact Nat.succ_pos _

theorem rank_exact_predecessor (S : TwoOrderCrossingSystem D α) (x : α)
    (hx : 1 < S.naturalRank x) :
    ∃ y, S.leftRank y < S.leftRank x ∧
      S.rightRank x < S.rightRank y ∧ S.naturalRank y + 1 = S.naturalRank x := by
  classical
  let T := Finset.univ.filter (fun y =>
    S.leftRank y < S.leftRank x ∧ S.rightRank x < S.rightRank y)
  have hrec : S.naturalRank x =
      Nat.succ (T.sup (rankTable S (S.leftRank x))) := S.naturalRank_eq_succ_sup x
  have hpos : 0 < S.naturalRank x - 1 := by omega
  have hle : S.naturalRank x - 1 ≤ T.sup (rankTable S (S.leftRank x)) := by omega
  obtain ⟨y,hy,hyr⟩ := (Finset.le_sup_iff (s := T)
    (f := rankTable S (S.leftRank x)) hpos).mp hle
  have hy' : S.leftRank y < S.leftRank x ∧ S.rightRank x < S.rightRank y := by
    simpa [T] using hy
  have hstable : S.naturalRank y = rankTable S (S.leftRank x) y :=
    rankTable_stable S y (Nat.succ_le_of_lt hy'.1) (by omega)
  have hlt := S.naturalRank_increases_on_inversion hy'.1 hy'.2
  exact ⟨y,hy'.1,hy'.2,by omega⟩

/-- Every positive smaller height occurs at an inversion predecessor. -/
theorem rank_predecessor_at_height (S : TwoOrderCrossingSystem D α) :
    ∀ n (x : α), S.naturalRank x = n → ∀ m, 0 < m → m < n →
    ∃ y, S.leftRank y < S.leftRank x ∧
      S.rightRank x < S.rightRank y ∧ S.naturalRank y = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx m hm hmn
    obtain ⟨y,hyL,hyR,hyh⟩ := S.rank_exact_predecessor x (by omega)
    by_cases h : S.naturalRank y = m
    · exact ⟨y,hyL,hyR,h⟩
    · obtain ⟨z,hzL,hzR,hzh⟩ :=
        ih (S.naturalRank y) (by omega) y rfl m hm (by omega)
      exact ⟨z,hzL.trans hyL,hyR.trans hzR,hzh⟩

theorem restricted_rank_le (S : TwoOrderCrossingSystem D α)
    (F : Finset α) (x : {x // x ∈ F}) :
    (S.restrictRecovery F).naturalRank x ≤ S.naturalRank x.1 := by
  by_contra! hn
  let T := S.restrictRecovery F
  change S.naturalRank x.1 < T.naturalRank x at hn
  have hseq := T.decreasingSequence_of_rank_ge (S.naturalRank x.1) x (by omega)
  have hge := S.rank_ge_of_chain_recovery (S.naturalRank x.1) x.1
    (S.chain_to_ambient_recovery F x.2 hseq)
  omega

/-- For a right-initial subset, ambient heights are nondecreasing on each
restricted increasing level (first claim in the proof of Lemma 2.5(1)). -/
theorem lowerRight_ambient_monotone (S : TwoOrderCrossingSystem D α)
    (F : Finset α)
    (hF : ∀ x ∈ F, ∀ y, S.rightRank y < S.rightRank x → y ∈ F) :
    ∀ n (x y : {x // x ∈ F}), (S.restrictRecovery F).naturalRank x = n →
    (S.restrictRecovery F).naturalRank y = n →
    S.leftRank x.1 < S.leftRank y.1 →
    S.naturalRank x.1 ≤ S.naturalRank y.1 := by
  let T := S.restrictRecovery F
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hx hy hxy
    by_contra! hbad
    have hypos := S.rank_positive y.1
    obtain ⟨u,huL,huR,huRank⟩ := S.rank_exact_predecessor x.1 (by omega)
    have hxyR : S.rightRank x.1 < S.rightRank y.1 :=
      T.same_naturalRank_is_increasing hxy (hx.trans hy.symm)
    have huRy : S.rightRank u ≤ S.rightRank y.1 := by
      by_contra! hh
      have hr := S.naturalRank_increases_on_inversion (huL.trans hxy) hh
      omega
    have huRne : S.rightRank u ≠ S.rightRank y.1 := by
      intro hh
      have he := S.rightRank_injective hh
      rw [he] at huL
      exact (lt_asymm hxy) huL
    have huRlt := lt_of_le_of_ne huRy huRne
    let u' : {x // x ∈ F} := ⟨u,hF y.1 y.2 u huRlt⟩
    have hur : T.naturalRank u' < n := by
      have hlt := T.naturalRank_increases_on_inversion (a := u') (b := x) huL huR
      change T.naturalRank x = n at hx
      omega
    have hupos := T.rank_positive u'
    obtain ⟨v,hvL,hvR,hvRank⟩ :=
      T.rank_predecessor_at_height n y hy (T.naturalRank u') hupos hur
    have huvR : S.rightRank u < S.rightRank v.1 := huRlt.trans hvR
    have huvL : S.leftRank u < S.leftRank v.1 := by
      by_contra! hh
      have hne : S.leftRank u ≠ S.leftRank v.1 := by
        intro he
        have eq := S.leftRank_injective he
        exact (ne_of_lt huvR) (congrArg S.rightRank eq)
      have hlt : S.leftRank v.1 < S.leftRank u := lt_of_le_of_ne hh hne.symm
      have inv := T.naturalRank_increases_on_inversion (a := v) (b := u') hlt huvR
      omega
    have hcomp := ih (T.naturalRank u') hur u' v rfl hvRank huvL
    have hvhy := S.naturalRank_increases_on_inversion (a := v.1) (b := y.1) hvL hvR
    change S.naturalRank u ≤ S.naturalRank v.1 at hcomp
    omega

/-- On one ambient increasing level, restricted heights are nonincreasing
(second claim of Lemma 2.5(1)). -/
theorem lowerRight_restricted_antitone (S : TwoOrderCrossingSystem D α)
    (F : Finset α)
    (hF : ∀ x ∈ F, ∀ y, S.rightRank y < S.rightRank x → y ∈ F)
    (x y : {x // x ∈ F})
    (hxy : S.leftRank x.1 < S.leftRank y.1)
    (hsame : S.naturalRank x.1 = S.naturalRank y.1) :
    (S.restrictRecovery F).naturalRank y ≤ (S.restrictRecovery F).naturalRank x := by
  let T := S.restrictRecovery F
  by_contra! hbad
  have hxpos := T.rank_positive x
  obtain ⟨v,hvL,hvR,hvRank⟩ := T.rank_predecessor_at_height
    (T.naturalRank y) y rfl (T.naturalRank x) hxpos hbad
  have hxyR := S.same_naturalRank_is_increasing hxy hsame
  have hxvR : S.rightRank x.1 < S.rightRank v.1 := hxyR.trans hvR
  have hxvL : S.leftRank x.1 < S.leftRank v.1 := by
    by_contra! hh
    have hne : S.leftRank x.1 ≠ S.leftRank v.1 := by
      intro he
      exact (ne_of_lt hxvR) (congrArg S.rightRank (S.leftRank_injective he))
    have hlt : S.leftRank v.1 < S.leftRank x.1 := lt_of_le_of_ne hh hne.symm
    have inv := T.naturalRank_increases_on_inversion (a := v) (b := x) hlt hxvR
    omega
  have hmon := S.lowerRight_ambient_monotone F hF (T.naturalRank x) x v rfl hvRank hxvL
  have hlt := S.naturalRank_increases_on_inversion (a := v.1) (b := y.1) hvL hvR
  omega


theorem successor_unique (S : TwoOrderCrossingSystem D α) {x y z : α}
    (hy : S.IsSuccessorRecovery x y) (hz : S.IsSuccessorRecovery x z) : y = z := by
  by_contra hne
  have hL : S.leftRank y ≠ S.leftRank z := fun h => hne (S.leftRank_injective h)
  rcases lt_or_gt_of_ne hL with h | h
  · exact hz.2.2 y hy.1.symm hy.2.1 h
  · exact hy.2.2 z hz.1.symm hz.2.1 h

theorem exists_successor_before (S : TwoOrderCrossingSystem D α)
    {x y : α} (hxy : S.leftRank x < S.leftRank y)
    (hRank : S.naturalRank x = S.naturalRank y) :
    ∃ z, S.IsSuccessorRecovery x z ∧ S.leftRank z ≤ S.leftRank y := by
  classical
  let T := Finset.univ.filter (fun z =>
    S.naturalRank z = S.naturalRank x ∧ S.leftRank x < S.leftRank z)
  have hy : y ∈ T := by simp [T,hRank,hxy]
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image T S.leftRank ⟨y,hy⟩
  have hz' : S.naturalRank z = S.naturalRank x ∧ S.leftRank x < S.leftRank z := by
    simpa [T] using hz
  refine ⟨z,⟨hz'.1.symm,hz'.2,?_⟩,hmin y hy⟩
  intro w hw h1 h2
  have hmem : w ∈ T := by simp [T,hw,h1]
  exact (not_lt_of_ge (hmin w hmem)) h2

def RestrictedSuccessor (S : TwoOrderCrossingSystem D α)
    (F : Finset α) (x : {x // x ∈ F}) (y : α) : Prop :=
  ∃ hy : y ∈ F, (S.restrictRecovery F).IsSuccessorRecovery x ⟨y,hy⟩

def SuccessorChanged (S : TwoOrderCrossingSystem D α)
    (F : Finset α) (x : {x // x ∈ F}) : Prop :=
  ∃ y, ¬ (S.IsSuccessorRecovery x.1 y ↔ S.RestrictedSuccessor F x y)

/-- If a later point has both the same ambient rank and the same
restricted rank, the earlier point cannot change successor. -/
theorem lowerRight_successor_stable_if_later_same_pair (S : TwoOrderCrossingSystem D α)
    (F : Finset α)
    (hF : ∀ x ∈ F, ∀ y, S.rightRank y < S.rightRank x → y ∈ F)
    (x y : {x // x ∈ F}) (hxy : S.leftRank x.1 < S.leftRank y.1)
    (hsub : (S.restrictRecovery F).naturalRank x = (S.restrictRecovery F).naturalRank y)
    (hamb : S.naturalRank x.1 = S.naturalRank y.1) :
    ¬ S.SuccessorChanged F x := by
  let T := S.restrictRecovery F
  obtain ⟨z,hz,hzy⟩ := T.exists_successor_before (x := x) (y := y) hxy hsub
  have hxz : S.leftRank x.1 < S.leftRank z.1 := hz.2.1
  have hzsub : T.naturalRank x = T.naturalRank z := hz.1
  have hhz : S.naturalRank x.1 ≤ S.naturalRank z.1 :=
    S.lowerRight_ambient_monotone F hF (T.naturalRank x) x z rfl hzsub.symm hxz
  have hzh : S.naturalRank z.1 ≤ S.naturalRank y.1 := by
    by_cases he : T.leftRank z = T.leftRank y
    · have e : z = y := T.leftRank_injective he
      rw [e]
    · exact S.lowerRight_ambient_monotone F hF (T.naturalRank x) z y
        hzsub.symm hsub.symm (lt_of_le_of_ne hzy he)
  have hzamb : S.naturalRank x.1 = S.naturalRank z.1 := by omega
  have hAmbient : S.IsSuccessorRecovery x.1 z.1 := by
    refine ⟨hzamb,hxz,?_⟩
    intro w hw h1 h2
    have hwr : S.rightRank w < S.rightRank z.1 :=
      S.same_naturalRank_is_increasing h2 (hw.trans hzamb)
    let w' : {x // x ∈ F} := ⟨w,hF z.1 z.2 w hwr⟩
    have hupper := S.lowerRight_restricted_antitone F hF x w' h1 hw.symm
    have hlower := S.lowerRight_restricted_antitone F hF w' z h2 (hw.trans hzamb)
    have hEq : T.naturalRank w' = T.naturalRank x := by
      change T.naturalRank w' ≤ T.naturalRank x at hupper
      change T.naturalRank z ≤ T.naturalRank w' at hlower
      omega
    exact hz.2.2 w' hEq h1 h2
  rintro ⟨w,hw⟩
  apply hw
  constructor
  · intro h
    have eq : w = z.1 := S.successor_unique h hAmbient
    subst w
    exact ⟨z.2,hz⟩
  · rintro ⟨hm,hs⟩
    have eq := T.successor_unique hs hz
    have eq' : w = z.1 := congrArg Subtype.val eq
    rw [eq']
    exact hAmbient

noncomputable instance instFintypeSuccessorChanged
    (S : TwoOrderCrossingSystem D α) (F : Finset α) :
    Fintype {x : {x // x ∈ F} // S.SuccessorChanged F x} :=
  Fintype.ofFinite _

/-- Right-initial restriction changes at most (k-1)^2 successors.
This weaker bound than the paper's binomial bound is sufficient for
the subsequent k² estimate per triangle-side pair. -/
theorem lowerRight_card_successorChanged (S : TwoOrderCrossingSystem D α)
    (F : Finset α)
    (hF : ∀ x ∈ F, ∀ y, S.rightRank y < S.rightRank x → y ∈ F)
    {k : ℕ} (hk : 2 ≤ k) (hno : ¬ S.HasDecreasingSequence k) :
    Fintype.card {x : {x // x ∈ F} // S.SuccessorChanged F x} ≤ (k-1)^2 := by
  classical
  let T := S.restrictRecovery F
  let X := {x : {x // x ∈ F} // S.SuccessorChanged F x}
  have hB (x : {x // x ∈ F}) : S.naturalRank x.1 < k :=
    S.naturalRank_lt_of_no_decreasingSequence (by omega) hno _
  have hA (x : {x // x ∈ F}) : T.naturalRank x < k :=
    lt_of_le_of_lt (S.restricted_rank_le F x) (hB x)
  let f : X → Fin (k-1) × Fin (k-1) := fun x =>
    (⟨T.naturalRank x.1 - 1, by have h := hA x.1; omega⟩,
     ⟨S.naturalRank x.1.1 - 1, by have h := hB x.1; omega⟩)
  have hinj : Function.Injective f := by
    intro x y he
    have hsub : T.naturalRank x.1 = T.naturalRank y.1 := by
      have hh := congrArg (fun z : Fin (k-1) × Fin (k-1) => z.1.val) he
      change T.naturalRank x.1 - 1 = T.naturalRank y.1 - 1 at hh
      have hp := T.rank_positive x.1
      have hq := T.rank_positive y.1
      omega
    have hamb : S.naturalRank x.1.1 = S.naturalRank y.1.1 := by
      have hh := congrArg (fun z : Fin (k-1) × Fin (k-1) => z.2.val) he
      change S.naturalRank x.1.1 - 1 = S.naturalRank y.1.1 - 1 at hh
      have hp := S.rank_positive x.1.1
      have hq := S.rank_positive y.1.1
      omega
    by_contra hne
    have hn : S.leftRank x.1.1 ≠ S.leftRank y.1.1 := fun h =>
      hne (Subtype.ext (Subtype.ext (S.leftRank_injective h)))
    rcases lt_or_gt_of_ne hn with h | h
    · exact S.lowerRight_successor_stable_if_later_same_pair F hF x.1 y.1 h hsub hamb x.2
    · exact S.lowerRight_successor_stable_if_later_same_pair F hF y.1 x.1 h hsub.symm hamb.symm y.2
  have hc := Fintype.card_le_of_injective f hinj
  simpa [X,pow_two] using hc


theorem upperRight_successor_iff (S : TwoOrderCrossingSystem D α)
    (F : Finset α)
    (hF : ∀ x ∈ F, ∀ y, y ∉ F → S.rightRank y < S.rightRank x)
    (x : {x // x ∈ F}) (y : α) :
    S.IsSuccessorRecovery x.1 y ↔ S.RestrictedSuccessor F x y := by
  let T := S.restrictRecovery F
  have hr (z : {z // z ∈ F}) :
      T.naturalRank z = S.naturalRank z.1 :=
    S.naturalRank_restrict_eq_of_predClosed F (S.predClosed_of_rightUpper F hF) z.2
  constructor
  · intro h
    have hy : y ∈ F := by
      by_contra hn
      have hlt := S.naturalRank_increases_on_inversion h.2.1 (hF x.1 x.2 y hn)
      exact (ne_of_lt hlt) h.1
    let y' : {z // z ∈ F} := ⟨y,hy⟩
    refine ⟨hy,⟨(hr x).trans (h.1.trans (hr y').symm),h.2.1,?_⟩⟩
    intro z hz h1 h2
    exact h.2.2 z.1 ((hr z).symm.trans (hz.trans (hr x))) h1 h2
  · rintro ⟨hy,h⟩
    let y' : {z // z ∈ F} := ⟨y,hy⟩
    refine ⟨(hr x).symm.trans (h.1.trans (hr y')),h.2.1,?_⟩
    intro z hz h1 h2
    have hzF : z ∈ F := by
      by_contra hn
      have hlt := S.naturalRank_increases_on_inversion h1 (hF x.1 x.2 z hn)
      omega
    let z' : {z // z ∈ F} := ⟨z,hzF⟩
    exact h.2.2 z' ((hr z').trans (hz.trans (hr x).symm)) h1 h2

theorem upperRight_no_successorChanged (S : TwoOrderCrossingSystem D α)
    (F : Finset α)
    (hF : ∀ x ∈ F, ∀ y, y ∉ F → S.rightRank y < S.rightRank x)
    (x : {x // x ∈ F}) : ¬ S.SuccessorChanged F x := by
  rintro ⟨y,hy⟩
  exact hy (S.upperRight_successor_iff F hF x y)

theorem leftInitial_successorChanged_iff_gain
    (S : TwoOrderCrossingSystem D α) (F : Finset α)
    (hF : ∀ x ∈ F, ∀ y, S.leftRank y < S.leftRank x → y ∈ F)
    (x : {x // x ∈ F}) :
    S.SuccessorChanged F x ↔ ∃ y, y ∉ F ∧ S.IsSuccessorRecovery x.1 y := by
  constructor
  · rintro ⟨y,hy⟩
    by_cases hmem : y ∈ F
    · exfalso
      apply hy
      constructor
      · intro hh
        exact ⟨hmem,(S.successor_restrict_iff_leftInitial_recovery F hF x.2 hmem).mpr hh⟩
      · rintro ⟨hm,hh⟩
        exact (S.successor_restrict_iff_leftInitial_recovery F hF x.2 hm).mp hh
    · refine ⟨y,hmem,?_⟩
      by_contra hn
      apply hy
      constructor
      · exact fun hh => False.elim (hn hh)
      · rintro ⟨hm,_⟩
        exact False.elim (hmem hm)
  · rintro ⟨y,hy,hs⟩
    refine ⟨y,?_⟩
    intro he
    exact hy ((he.mp hs).choose)

theorem leftInitial_card_successorChanged
    (S : TwoOrderCrossingSystem D α) (F : Finset α)
    (hF : ∀ x ∈ F, ∀ y, S.leftRank y < S.leftRank x → y ∈ F)
    {k : ℕ} (hk : 2 ≤ k) (hno : ¬ S.HasDecreasingSequence k) :
    Fintype.card {x : {x // x ∈ F} // S.SuccessorChanged F x} ≤ k-1 := by
  classical
  let f : {x : {x // x ∈ F} // S.SuccessorChanged F x} →
      {x // x ∈ S.successorGainsRecovery F} := fun x =>
    ⟨x.1.1, by
      have h := (S.leftInitial_successorChanged_iff_gain F hF x.1).mp x.2
      simpa [successorGainsRecovery,x.1.2] using h⟩
  have hi : Function.Injective f := by
    intro x y he
    have hval : x.1.1 = y.1.1 := congrArg (fun z => z.val) he
    exact Subtype.ext (Subtype.ext hval)
  have hcard := Fintype.card_le_of_injective f hi
  exact hcard.trans (by simpa using S.card_successorGains_le_recovery F hF hk hno)

theorem no_successor_rank_injective (S : TwoOrderCrossingSystem D α) :
    Function.Injective (fun x : {x // ¬ ∃ y, S.IsSuccessorRecovery x y} =>
      S.naturalRank x.1) := by
  intro x y h
  by_contra hne
  have hL : S.leftRank x.1 ≠ S.leftRank y.1 :=
    fun hh => hne (Subtype.ext (S.leftRank_injective hh))
  rcases lt_or_gt_of_ne hL with hl | hl
  · obtain ⟨z,hz,_⟩ := S.exists_successor_before hl h
    exact x.2 ⟨z,hz⟩
  · obtain ⟨z,hz,_⟩ := S.exists_successor_before hl h.symm
    exact y.2 ⟨z,hz⟩

noncomputable instance instFintypeNoSuccessor (S : TwoOrderCrossingSystem D α) :
    Fintype {x // ¬ ∃ y, S.IsSuccessorRecovery x y} :=
  Fintype.ofFinite _

theorem card_no_successor_le (S : TwoOrderCrossingSystem D α)
    {k : ℕ} (hk : 2 ≤ k) (hno : ¬ S.HasDecreasingSequence k) :
    Fintype.card {x // ¬ ∃ y, S.IsSuccessorRecovery x y} ≤ k-1 := by
  classical
  let f : {x // ¬ ∃ y, S.IsSuccessorRecovery x y} → Fin (k-1) := fun x =>
    ⟨S.naturalRank x.1-1,by
      have h := S.naturalRank_lt_of_no_decreasingSequence (by omega) hno x.1
      omega⟩
  have hi : Function.Injective f := by
    intro x y he
    have hh := congrArg Fin.val he
    change S.naturalRank x.1 - 1 = S.naturalRank y.1 - 1 at hh
    have hx := S.rank_positive x.1
    have hy := S.rank_positive y.1
    apply S.no_successor_rank_injective
    change S.naturalRank x.1 = S.naturalRank y.1
    omega
  simpa using Fintype.card_le_of_injective f hi


/-- Reverse both orders and exchange their roles. Inversion predecessors
are unchanged, while increasing successors become predecessors. -/
def reversedSwap (S : TwoOrderCrossingSystem D α) : TwoOrderCrossingSystem D α where
  leftRank := fun x => (Finset.univ.sup S.rightRank) - S.rightRank x
  rightRank := fun x => (Finset.univ.sup S.leftRank) - S.leftRank x
  leftRank_injective := by
    intro a b h
    have ha : S.rightRank a ≤ Finset.univ.sup S.rightRank := Finset.le_sup (Finset.mem_univ a)
    have hb : S.rightRank b ≤ Finset.univ.sup S.rightRank := Finset.le_sup (Finset.mem_univ b)
    change Finset.univ.sup S.rightRank - S.rightRank a = Finset.univ.sup S.rightRank - S.rightRank b at h
    apply S.rightRank_injective
    omega
  rightRank_injective := by
    intro a b h
    have ha : S.leftRank a ≤ Finset.univ.sup S.leftRank := Finset.le_sup (Finset.mem_univ a)
    have hb : S.leftRank b ≤ Finset.univ.sup S.leftRank := Finset.le_sup (Finset.mem_univ b)
    change Finset.univ.sup S.leftRank - S.leftRank a = Finset.univ.sup S.leftRank - S.leftRank b at h
    apply S.leftRank_injective
    omega
  edge := S.edge
  order_swap_cross := by
    intro a b hl hr
    change Finset.univ.sup S.rightRank - S.rightRank a <
      Finset.univ.sup S.rightRank - S.rightRank b at hl
    change Finset.univ.sup S.leftRank - S.leftRank b <
      Finset.univ.sup S.leftRank - S.leftRank a at hr
    exact S.order_swap_cross a b (by omega) (by omega)

theorem reversedSwap_left_lt (S : TwoOrderCrossingSystem D α) (a b : α) :
    S.reversedSwap.leftRank a < S.reversedSwap.leftRank b ↔ S.rightRank b < S.rightRank a := by
  change Finset.univ.sup S.rightRank - S.rightRank a <
    Finset.univ.sup S.rightRank - S.rightRank b ↔ _
  have ha : S.rightRank a ≤ Finset.univ.sup S.rightRank := Finset.le_sup (Finset.mem_univ a)
  have hb : S.rightRank b ≤ Finset.univ.sup S.rightRank := Finset.le_sup (Finset.mem_univ b)
  omega

theorem reversedSwap_right_lt (S : TwoOrderCrossingSystem D α) (a b : α) :
    S.reversedSwap.rightRank a < S.reversedSwap.rightRank b ↔ S.leftRank b < S.leftRank a := by
  change Finset.univ.sup S.leftRank - S.leftRank a <
    Finset.univ.sup S.leftRank - S.leftRank b ↔ _
  have ha : S.leftRank a ≤ Finset.univ.sup S.leftRank := Finset.le_sup (Finset.mem_univ a)
  have hb : S.leftRank b ≤ Finset.univ.sup S.leftRank := Finset.le_sup (Finset.mem_univ b)
  omega

/-- Longest-chain ranks depend only on the inversion predecessor relation,
not the actual numerical ranks. -/
theorem rank_eq_of_same_inversions (S T : TwoOrderCrossingSystem D α)
    (h : ∀ a b, (S.leftRank a < S.leftRank b ∧ S.rightRank b < S.rightRank a) ↔
      (T.leftRank a < T.leftRank b ∧ T.rightRank b < T.rightRank a))
    (x : α) : S.naturalRank x = T.naturalRank x := by
  have transport (U W : TwoOrderCrossingSystem D α)
      (hUW : ∀ a b, (U.leftRank a < U.leftRank b ∧ U.rightRank b < U.rightRank a) →
      (W.leftRank a < W.leftRank b ∧ W.rightRank b < W.rightRank a))
      (z : α) : U.naturalRank z ≤ W.naturalRank z := by
    obtain ⟨f,hf,he,hchain⟩ := U.decreasingSequence_of_rank_ge
      (U.naturalRank z - 1) z (by have hp := U.rank_positive z; omega)
    have hseq : W.HasDecreasingSequenceEndingAt (U.naturalRank z - 1) z :=
      ⟨f,hf,he,fun i j hij => hUW _ _ (hchain i j hij)⟩
    have hle := W.rank_ge_of_chain_recovery _ z hseq
    omega
  exact le_antisymm (transport S T (fun a b => (h a b).mp) x)
    (transport T S (fun a b => (h a b).mpr) x)

theorem reversedSwap_rank (S : TwoOrderCrossingSystem D α) (a : α) :
    S.reversedSwap.naturalRank a = S.naturalRank a := by
  apply rank_eq_of_same_inversions
  intro x y
  rw [S.reversedSwap_left_lt,S.reversedSwap_right_lt]
  exact and_comm

theorem reversedSwap_restrict_rank (S : TwoOrderCrossingSystem D α)
    (F : Finset α) (a : {x // x ∈ F}) :
    (S.reversedSwap.restrictRecovery F).naturalRank a =
      (S.restrictRecovery F).naturalRank a := by
  apply rank_eq_of_same_inversions
  intro x y
  change (S.reversedSwap.leftRank x.1 < S.reversedSwap.leftRank y.1 ∧
    S.reversedSwap.rightRank y.1 < S.reversedSwap.rightRank x.1) ↔
    (S.leftRank x.1 < S.leftRank y.1 ∧ S.rightRank y.1 < S.rightRank x.1)
  rw [S.reversedSwap_left_lt,S.reversedSwap_right_lt]
  exact and_comm

/-- If two points of the right-initial subset have the same pair of
ranks, the later point has the same predecessor before and after restriction. -/
theorem lowerRight_predecessor_stable_if_earlier_same_pair
    (S : TwoOrderCrossingSystem D α) (F : Finset α)
    (hF : ∀ x ∈ F, ∀ y, S.rightRank y < S.rightRank x → y ∈ F)
    (x y : {x // x ∈ F}) (hxy : S.leftRank x.1 < S.leftRank y.1)
    (hsub : (S.restrictRecovery F).naturalRank x = (S.restrictRecovery F).naturalRank y)
    (hamb : S.naturalRank x.1 = S.naturalRank y.1) :
    ∀ w, S.IsSuccessorRecovery w y.1 ↔
      ∃ hw : w ∈ F, (S.restrictRecovery F).IsSuccessorRecovery ⟨w,hw⟩ y := by
  classical
  let T := S.restrictRecovery F
  let A := Finset.univ.filter (fun z : {x // x ∈ F} =>
    T.naturalRank z = T.naturalRank y ∧ T.leftRank z < T.leftRank y)
  have hxA : x ∈ A := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,hsub,hxy⟩
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image A T.leftRank ⟨x,hxA⟩
  have hz' : T.naturalRank z = T.naturalRank y ∧ T.leftRank z < T.leftRank y := by
    simpa [A] using hz
  have hxz := hmax x hxA
  have hsz : T.IsSuccessorRecovery z y := by
    refine ⟨hz'.1,hz'.2,?_⟩
    intro v hv h1 h2
    have hvA : v ∈ A := by simp [A,hv.trans hz'.1,h2]
    exact (not_lt_of_ge (hmax v hvA)) h1
  have hza : S.naturalRank z.1 = S.naturalRank y.1 := by
    have hzy := S.lowerRight_ambient_monotone F hF (T.naturalRank y) z y hz'.1 rfl hz'.2
    by_cases he : T.leftRank x = T.leftRank z
    · have eq := T.leftRank_injective he
      rw [← eq,hamb]
    · have hmon := S.lowerRight_ambient_monotone F hF (T.naturalRank y) x z hsub hz'.1 (lt_of_le_of_ne hxz he)
      omega
  have hsz' : S.IsSuccessorRecovery z.1 y.1 := by
    refine ⟨hza,hz'.2,?_⟩
    intro w hw h1 h2
    have hwr := S.same_naturalRank_is_increasing h2 (hw.trans hza)
    let w' : {x // x ∈ F} := ⟨w,hF y.1 y.2 w hwr⟩
    have hupper := S.lowerRight_restricted_antitone F hF z w' h1 hw.symm
    have hlower := S.lowerRight_restricted_antitone F hF w' y h2 (hw.trans hza)
    have hEq : T.naturalRank w' = T.naturalRank z := by
      change T.naturalRank w' ≤ T.naturalRank z at hupper
      change T.naturalRank y ≤ T.naturalRank w' at hlower
      omega
    exact hsz.2.2 w' hEq h1 h2
  have pred_unique (U : TwoOrderCrossingSystem D α) {a b c : α}
      (ha : U.IsSuccessorRecovery a c) (hb : U.IsSuccessorRecovery b c) : a = b := by
    by_contra hn
    rcases lt_or_gt_of_ne (fun h => hn (U.leftRank_injective h)) with h | h
    · exact ha.2.2 b (hb.1.trans ha.1.symm) h hb.2.1
    · exact hb.2.2 a (ha.1.trans hb.1.symm) h ha.2.1
  intro w
  constructor
  · intro hw
    have he := pred_unique S hw hsz'
    subst w
    exact ⟨z.2,hsz⟩
  · rintro ⟨hw,hh⟩
    have he : (⟨w,hw⟩ : {x // x ∈ F}) = z := by
      by_contra hn
      rcases lt_or_gt_of_ne (fun h => hn (T.leftRank_injective h)) with h | h
      · exact hh.2.2 z (hsz.1.trans hh.1.symm) h hsz.2.1
      · exact hsz.2.2 ⟨w,hw⟩ (hh.1.trans hsz.1.symm) h hh.2.1
    have hv : w = z.1 := congrArg Subtype.val he
    simpa [hv] using hsz'


theorem successor_reverse_of_same_rank
    (S T : TwoOrderCrossingSystem D α)
    (hRank : ∀ x, T.naturalRank x = S.naturalRank x)
    (hLeft : ∀ a b, T.leftRank a < T.leftRank b ↔ S.rightRank b < S.rightRank a)
    (hRight : ∀ a b, T.rightRank a < T.rightRank b ↔ S.leftRank b < S.leftRank a)
    (a b : α) :
    S.IsSuccessorRecovery a b ↔ T.IsSuccessorRecovery b a := by
  constructor
  · intro h
    have hEq : T.naturalRank b = T.naturalRank a := by rw [hRank,hRank,h.1]
    refine ⟨hEq,(hLeft b a).mpr (S.same_naturalRank_is_increasing h.2.1 h.1),?_⟩
    intro z hz h1 h2
    have hza : S.naturalRank z = S.naturalRank a := by
      rw [hRank,hRank] at hz
      exact hz.trans h.1.symm
    have haZ := (hRight z a).mp (T.same_naturalRank_is_increasing h2 (hz.trans hEq))
    have hzB := (hRight b z).mp (T.same_naturalRank_is_increasing h1 hz.symm)
    exact h.2.2 z hza haZ hzB
  · intro h
    have hEq : S.naturalRank a = S.naturalRank b := by
      exact (hRank a).symm.trans (h.1.symm.trans (hRank b))
    refine ⟨hEq,(hRight b a).mp (T.same_naturalRank_is_increasing h.2.1 h.1),?_⟩
    intro z hz h1 h2
    have hzT : T.naturalRank z = T.naturalRank b := by
      rw [hRank,hRank]
      exact hz.trans hEq
    have hbZ := (hLeft b z).mpr (S.same_naturalRank_is_increasing h2 (hz.trans hEq))
    have hzA := (hLeft z a).mpr (S.same_naturalRank_is_increasing h1 hz.symm)
    exact h.2.2 z hzT hbZ hzA

theorem reversedSwap_successor (S : TwoOrderCrossingSystem D α) (a b : α) :
    S.IsSuccessorRecovery a b ↔ S.reversedSwap.IsSuccessorRecovery b a :=
  successor_reverse_of_same_rank S S.reversedSwap S.reversedSwap_rank
    S.reversedSwap_left_lt S.reversedSwap_right_lt a b

theorem reversedSwap_restrict_successor (S : TwoOrderCrossingSystem D α)
    (F : Finset α) (a b : {x // x ∈ F}) :
    (S.restrictRecovery F).IsSuccessorRecovery a b ↔
      (S.reversedSwap.restrictRecovery F).IsSuccessorRecovery b a :=
  successor_reverse_of_same_rank (S.restrictRecovery F) (S.reversedSwap.restrictRecovery F)
    (S.reversedSwap_restrict_rank F) (fun x y => S.reversedSwap_left_lt x.1 y.1)
    (fun x y => S.reversedSwap_right_lt x.1 y.1) a b

theorem leftFinal_successor_stable_if_later_same_pair
    (S : TwoOrderCrossingSystem D α) (F : Finset α)
    (hF : ∀ x ∈ F, ∀ y, S.leftRank x < S.leftRank y → y ∈ F)
    (x y : {x // x ∈ F}) (hxy : S.leftRank x.1 < S.leftRank y.1)
    (hsub : (S.restrictRecovery F).naturalRank x = (S.restrictRecovery F).naturalRank y)
    (hamb : S.naturalRank x.1 = S.naturalRank y.1) :
    ¬ S.SuccessorChanged F x := by
  let U := S.reversedSwap
  have hF' : ∀ a ∈ F, ∀ b, U.rightRank b < U.rightRank a → b ∈ F :=
    fun a ha b hb => hF a ha b ((S.reversedSwap_right_lt b a).mp hb)
  have hL : U.leftRank y.1 < U.leftRank x.1 :=
    (S.reversedSwap_left_lt y.1 x.1).mpr (S.same_naturalRank_is_increasing hxy hamb)
  have hsub' : (U.restrictRecovery F).naturalRank y = (U.restrictRecovery F).naturalRank x := by
    change (S.reversedSwap.restrictRecovery F).naturalRank y =
      (S.reversedSwap.restrictRecovery F).naturalRank x
    rw [S.reversedSwap_restrict_rank,S.reversedSwap_restrict_rank,hsub]
  have hamb' : U.naturalRank y.1 = U.naturalRank x.1 := by
    change S.reversedSwap.naturalRank y.1 = S.reversedSwap.naturalRank x.1
    rw [S.reversedSwap_rank,S.reversedSwap_rank,hamb]
  have hp := U.lowerRight_predecessor_stable_if_earlier_same_pair F hF' y x hL hsub' hamb'
  rintro ⟨w,hw⟩
  apply hw
  constructor
  · intro h
    obtain ⟨hm,hs⟩ := (hp w).mp ((S.reversedSwap_successor x.1 w).mp h)
    exact ⟨hm,(S.reversedSwap_restrict_successor F x ⟨w,hm⟩).mpr hs⟩
  · rintro ⟨hm,hs⟩
    exact (S.reversedSwap_successor x.1 w).mpr
      ((hp w).mpr ⟨hm,(S.reversedSwap_restrict_successor F x ⟨w,hm⟩).mp hs⟩)

theorem leftFinal_card_successorChanged (S : TwoOrderCrossingSystem D α)
    (F : Finset α)
    (hF : ∀ x ∈ F, ∀ y, S.leftRank x < S.leftRank y → y ∈ F)
    {k : ℕ} (hk : 2 ≤ k) (hno : ¬ S.HasDecreasingSequence k) :
    Fintype.card {x : {x // x ∈ F} // S.SuccessorChanged F x} ≤ (k-1)^2 := by
  classical
  let T := S.restrictRecovery F
  let X := {x : {x // x ∈ F} // S.SuccessorChanged F x}
  have hB (x : {x // x ∈ F}) : S.naturalRank x.1 < k :=
    S.naturalRank_lt_of_no_decreasingSequence (by omega) hno _
  have hA (x : {x // x ∈ F}) : T.naturalRank x < k :=
    lt_of_le_of_lt (S.restricted_rank_le F x) (hB x)
  let f : X → Fin (k-1) × Fin (k-1) := fun x =>
    (⟨T.naturalRank x.1 - 1, by have h := hA x.1; omega⟩,
     ⟨S.naturalRank x.1.1 - 1, by have h := hB x.1; omega⟩)
  have hinj : Function.Injective f := by
    intro x y he
    have hsub : T.naturalRank x.1 = T.naturalRank y.1 := by
      have hh := congrArg (fun z : Fin (k-1) × Fin (k-1) => z.1.val) he
      change T.naturalRank x.1 - 1 = T.naturalRank y.1 - 1 at hh
      have hp := T.rank_positive x.1
      have hq := T.rank_positive y.1
      omega
    have hamb : S.naturalRank x.1.1 = S.naturalRank y.1.1 := by
      have hh := congrArg (fun z : Fin (k-1) × Fin (k-1) => z.2.val) he
      change S.naturalRank x.1.1 - 1 = S.naturalRank y.1.1 - 1 at hh
      have hp := S.rank_positive x.1.1
      have hq := S.rank_positive y.1.1
      omega
    by_contra hne
    have hn : S.leftRank x.1.1 ≠ S.leftRank y.1.1 := fun h =>
      hne (Subtype.ext (Subtype.ext (S.leftRank_injective h)))
    rcases lt_or_gt_of_ne hn with h | h
    · exact S.leftFinal_successor_stable_if_later_same_pair F hF x.1 y.1 h hsub hamb x.2
    · exact S.leftFinal_successor_stable_if_later_same_pair F hF y.1 x.1 h hsub.symm hamb.symm y.2
  have hc := Fintype.card_le_of_injective f hinj
  simpa [X,pow_two] using hc


end PSS.Topology.TwoOrderCrossingSystem

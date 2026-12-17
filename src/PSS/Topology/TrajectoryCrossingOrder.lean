module

public import PSS.Topology.CrossingOrders
public import PSS.Topology.XMonotoneRecovery

@[expose] public section

noncomputable section
namespace PSS.Topology

/-- The three ordered destinations for a curve entering a triangle through side `A → B`:
* `0` = exits through the left side `AC`,
* `1` = terminates at the opposite vertex `C`,
* `2` = exits through the right side `BC`. -/
abbrev TriangleExitKind := Fin 3

/-- A finite trajectory word recording triangle exit choices, paired with
the cut coordinate on the final entry side reached before terminating at a vertex. -/
structure TrajKey where
  word : List TriangleExitKind
  lastPos : ℝ

namespace TrajKey

/-- Strict lexicographic order on trajectory words, breaking ties by `lastPos`. -/
def lt (a b : TrajKey) : Prop :=
  List.Lex (· < ·) a.word b.word ∨ (a.word = b.word ∧ a.lastPos < b.lastPos)

instance : LT TrajKey := ⟨TrajKey.lt⟩

theorem lt_iff (a b : TrajKey) :
    a < b ↔ List.Lex (· < ·) a.word b.word ∨ (a.word = b.word ∧ a.lastPos < b.lastPos) :=
  Iff.rfl

theorem lt_irrefl (a : TrajKey) : ¬ a < a := by
  rintro (hlex | ⟨_, hpos⟩)
  · exact _root_.lt_irrefl a.word hlex
  · exact _root_.lt_irrefl _ hpos

theorem lt_trans {a b c : TrajKey} (hab : a < b) (hbc : b < c) : a < c := by
  rcases hab with hab | ⟨hwab, hpab⟩ <;> rcases hbc with hbc | ⟨hwbc, hpbc⟩
  · exact Or.inl (show a.word < c.word from
      _root_.lt_trans (show a.word < b.word from hab) (show b.word < c.word from hbc))
  · left; rwa [← hwbc]
  · left; rwa [hwab]
  · exact Or.inr ⟨hwab.trans hwbc, _root_.lt_trans hpab hpbc⟩

theorem lt_asymm {a b : TrajKey} (hab : a < b) : ¬ b < a :=
  fun hba => lt_irrefl a (lt_trans hab hba)

theorem trichotomous (a b : TrajKey) : a < b ∨ a = b ∨ b < a := by
  by_cases hw : a.word = b.word
  · rcases lt_trichotomy a.lastPos b.lastPos with hp | hp | hp
    · exact Or.inl (Or.inr ⟨hw, hp⟩)
    · right; left
      cases a; cases b
      dsimp at hw hp
      subst hw hp
      rfl
    · exact Or.inr (Or.inr (Or.inr ⟨hw.symm, hp⟩))
  · rcases lt_trichotomy a.word b.word with h | h | h
    · exact Or.inl (Or.inl h)
    · exact False.elim (hw h)
    · exact Or.inr (Or.inr (Or.inl h))

theorem cons_lt_cons_iff {d : TriangleExitKind} {w₁ w₂ : List TriangleExitKind}
    {p₁ p₂ : ℝ} :
    TrajKey.mk (d :: w₁) p₁ < TrajKey.mk (d :: w₂) p₂ ↔
    TrajKey.mk w₁ p₁ < TrajKey.mk w₂ p₂ := by
  simp only [lt_iff, List.cons.injEq, true_and]
  constructor
  · rintro (h | ⟨hw, hp⟩)
    · cases h with
      | rel hlt => exact False.elim ((_root_.lt_irrefl d) hlt)
      | cons htail => exact Or.inl htail
    · exact Or.inr ⟨hw, hp⟩
  · rintro (h | ⟨hw, hp⟩)
    · exact Or.inl (List.Lex.cons h)
    · exact Or.inr ⟨hw, hp⟩

theorem cons_lt_of_head_lt {d₁ d₂ : TriangleExitKind} (hd : d₁ < d₂)
    (w₁ w₂ : List TriangleExitKind) (p₁ p₂ : ℝ) :
    TrajKey.mk (d₁ :: w₁) p₁ < TrajKey.mk (d₂ :: w₂) p₂ :=
  Or.inl (List.Lex.rel hd)

/-- Strict total order on `TrajKey` packaged as a classical `LinearOrder`. -/
noncomputable instance instLinearOrder : LinearOrder TrajKey where
  le a b := a < b ∨ a = b
  lt a b := a < b
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with hab | rfl
    · rcases hbc with hbc | rfl
      · exact Or.inl (lt_trans hab hbc)
      · exact Or.inl hab
    · exact hbc
  le_antisymm a b hab hba := by
    rcases hab with hab | rfl
    · rcases hba with hba | rfl
      · exact False.elim (lt_asymm hab hba)
      · rfl
    · rfl
  le_total a b := by
    rcases trichotomous a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (hba | rfl)
      · exact lt_asymm h hba
      · exact lt_irrefl _ h
    · rintro ⟨h | rfl, hnot⟩
      · exact h
      · exact False.elim (hnot (Or.inr rfl))
  toDecidableLE := Classical.decRel _

end TrajKey

/-- Inductive representation of a finite curve trajectory through empty triangles
starting from an oriented side `s` at coordinate `pos`:
* `apex s pos`: curve terminates at the vertex opposite `s` (exit code `1`),
* `step s pos dir next`: curve exits through the left side (`dir = false`, code `0`)
  or the right side (`dir = true`, code `2`), continuing along `next`. -/
inductive TrajPath (Side : Type*)
  | apex (s : Side) (pos : ℝ) : TrajPath Side
  | step (s : Side) (pos : ℝ) (dir : Bool) (next : TrajPath Side) : TrajPath Side

namespace TrajPath

variable {Side : Type*}

/-- The starting oriented side of a trajectory path. -/
def headSide : TrajPath Side → Side
  | apex s _ => s
  | step s _ _ _ => s

/-- The starting coordinate along `headSide`. -/
def headPos : TrajPath Side → ℝ
  | apex _ p => p
  | step _ p _ _ => p

/-- The destination code of the first triangle step (`0` left, `1` apex, `2` right). -/
def headDest : TrajPath Side → TriangleExitKind
  | apex _ _ => 1
  | step _ _ false _ => 0
  | step _ _ true _ => 2

/-- The lexicographic trajectory key. -/
def key : TrajPath Side → TrajKey
  | apex _ p => ⟨[1], p⟩
  | step _ _ false next =>
      let k := next.key
      ⟨0 :: k.word, k.lastPos⟩
  | step _ _ true next =>
      let k := next.key
      ⟨2 :: k.word, k.lastPos⟩

/-- Two distinct trajectories are `Compatible` if, whenever they enter the same
oriented side and take the same non-apex exit (`0` or `2`), they enter the same
next oriented side at distinct coordinates. In the actual mesh drawing this
follows from triangulation determinism and `meshSideEvent_coordinate_injective`. -/
def Compatible : TrajPath Side → TrajPath Side → Prop
  | apex _ _, _ => True
  | _, apex _ _ => True
  | step s₁ _ d₁ n₁, step s₂ _ d₂ n₂ =>
      (s₁ = s₂ ∧ d₁ = d₂ →
        n₁.headSide = n₂.headSide ∧ n₁.headPos ≠ n₂.headPos ∧ Compatible n₁ n₂)

/-- A concrete crossing witness inside one triangle entered through `entrySide`
with `entryPosX < entryPosY`. Either the destinations are reversed
(`destY < destX`), or both exit through the same side with reversed coordinates
(`exitPosY < exitPosX`). -/
structure Divergence (Side : Type*) where
  entrySide : Side
  entryPosX : ℝ
  entryPosY : ℝ
  entry_lt : entryPosX < entryPosY
  destX : TriangleExitKind
  destY : TriangleExitKind
  outcome :
    destY < destX ∨
    ∃ (_exitSide : Side) (exitPosX exitPosY : ℝ),
      destX = destY ∧ exitPosY < exitPosX

/-- Master induction theorem: if two compatible finite trajectories start on the
same oriented side with `headPos` ordered `X < Y` and their `TrajKey` is reversed
(`Y.key < X.key`), then along their common prefix there exists a triangle step
witnessing a genuine `Divergence`. -/
theorem key_reversal_forces_divergence :
    ∀ (X Y : TrajPath Side),
      X.headSide = Y.headSide →
      X.headPos < Y.headPos →
      Y.key < X.key →
      Compatible X Y →
      Nonempty (Divergence Side)
  | apex s₁ p₁, apex s₂ p₂, _, hpos, hkey, _ => by
      simp only [headPos] at hpos
      simp only [key] at hkey
      have h := TrajKey.cons_lt_cons_iff.mp hkey
      rcases h with hlex | ⟨_, hlast⟩
      · cases hlex
      · exact False.elim (lt_asymm hpos hlast)
  | apex s₁ p₁, step s₂ p₂ false n₂, _, hpos, _, _ =>
      ⟨⟨s₁, p₁, p₂, hpos, 1, 0, Or.inl (by decide)⟩⟩
  | apex s₁ p₁, step s₂ p₂ true n₂, _, _, hkey, _ => by
      simp only [key] at hkey
      exact False.elim (TrajKey.lt_asymm
        (TrajKey.cons_lt_of_head_lt (show (1 : Fin 3) < 2 by decide) _ _ _ _) hkey)
  | step s₁ p₁ false n₁, apex s₂ p₂, _, _, hkey, _ => by
      simp only [key] at hkey
      exact False.elim (TrajKey.lt_asymm
        (TrajKey.cons_lt_of_head_lt (show (0 : Fin 3) < 1 by decide) _ _ _ _) hkey)
  | step s₁ p₁ true n₁, apex s₂ p₂, _, hpos, _, _ =>
      ⟨⟨s₁, p₁, p₂, hpos, 2, 1, Or.inl (by decide)⟩⟩
  | step s₁ p₁ false n₁, step s₂ p₂ true n₂, _, _, hkey, _ => by
      simp only [key] at hkey
      exact False.elim (TrajKey.lt_asymm
        (TrajKey.cons_lt_of_head_lt (show (0 : Fin 3) < 2 by decide) _ _ _ _) hkey)
  | step s₁ p₁ true n₁, step s₂ p₂ false n₂, _, hpos, _, _ =>
      ⟨⟨s₁, p₁, p₂, hpos, 2, 0, Or.inl (by decide)⟩⟩
  | step s₁ p₁ false n₁, step s₂ p₂ false n₂, hside, hpos, hkey, hcompat => by
      simp only [headSide] at hside
      simp only [headPos] at hpos
      simp only [key] at hkey
      have hkey' : n₂.key < n₁.key := TrajKey.cons_lt_cons_iff.mp hkey
      obtain ⟨hs', hne', hc'⟩ := hcompat ⟨hside, rfl⟩
      rcases lt_or_gt_of_ne hne' with hp' | hp'
      · exact key_reversal_forces_divergence n₁ n₂ hs' hp' hkey' hc'
      · exact ⟨⟨s₁, p₁, p₂, hpos, 0, 0, Or.inr ⟨n₁.headSide, n₁.headPos, n₂.headPos, rfl, hp'⟩⟩⟩
  | step s₁ p₁ true n₁, step s₂ p₂ true n₂, hside, hpos, hkey, hcompat => by
      simp only [headSide] at hside
      simp only [headPos] at hpos
      simp only [key] at hkey
      have hkey' : n₂.key < n₁.key := TrajKey.cons_lt_cons_iff.mp hkey
      obtain ⟨hs', hne', hc'⟩ := hcompat ⟨hside, rfl⟩
      rcases lt_or_gt_of_ne hne' with hp' | hp'
      · exact key_reversal_forces_divergence n₁ n₂ hs' hp' hkey' hc'
      · exact ⟨⟨s₁, p₁, p₂, hpos, 2, 2, Or.inr ⟨n₁.headSide, n₁.headPos, n₂.headPos, rfl, hp'⟩⟩⟩

/-- Two-sided trajectory inversion: if two events on the same oriented side
have distinct starting coordinates, and `leftKey a < leftKey b` while
`rightKey b < rightKey a`, then a genuine `Divergence` occurs either on the
left trajectory (if `pos b < pos a`) or on the right trajectory (if `pos a < pos b`). -/
theorem two_sided_inversion_forces_divergence
    (La Lb Ra Rb : TrajPath Side)
    (hLside : La.headSide = Lb.headSide)
    (hRside : Ra.headSide = Rb.headSide)
    (hLpos : La.headPos = Ra.headPos)
    (hRpos : Lb.headPos = Rb.headPos)
    (hpos_ne : Ra.headPos ≠ Rb.headPos)
    (hLkey : La.key < Lb.key)
    (hRkey : Rb.key < Ra.key)
    (hLcompat : Compatible Lb La)
    (hRcompat : Compatible Ra Rb) :
    Nonempty (Divergence Side) := by
  rcases lt_or_gt_of_ne hpos_ne with hlt | hgt
  · exact key_reversal_forces_divergence Ra Rb hRside hlt hRkey hRcompat
  · have hgtL : Lb.headPos < La.headPos := by rwa [hLpos, hRpos]
    exact key_reversal_forces_divergence Lb La hLside.symm hgtL hLkey hLcompat

end TrajPath

/-- A finite event family equipped with left and right finite triangle trajectories
whose divergences witness crossings in the drawing `D`. -/
structure TwoSidedTrajectorySystem {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (D : Drawing G) (Side α : Type*) [Fintype α] where
  edge : α → Edge G
  leftPath : α → TrajPath Side
  rightPath : α → TrajPath Side
  leftKey_injective : Function.Injective (fun a => (leftPath a).key)
  rightKey_injective : Function.Injective (fun a => (rightPath a).key)
  same_left_side : ∀ a b, (leftPath a).headSide = (leftPath b).headSide
  same_right_side : ∀ a b, (rightPath a).headSide = (rightPath b).headSide
  start_pos_eq : ∀ a, (leftPath a).headPos = (rightPath a).headPos
  start_pos_injective : Function.Injective (fun a => (rightPath a).headPos)
  left_compat : ∀ a b, a ≠ b → TrajPath.Compatible (leftPath a) (leftPath b)
  right_compat : ∀ a b, a ≠ b → TrajPath.Compatible (rightPath a) (rightPath b)
  divergence_crosses_left : ∀ a b, a ≠ b →
    Nonempty (TrajPath.Divergence Side) → D.Crosses (edge a) (edge b)
  divergence_crosses_right : ∀ a b, a ≠ b →
    Nonempty (TrajPath.Divergence Side) → D.Crosses (edge a) (edge b)

namespace TwoSidedTrajectorySystem

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}
variable {D : Drawing G} {Side α : Type*} [Fintype α]

/-- Rank a finite family strictly order-preservingly into `ℕ` using any
`LinearOrder` on the key type. -/
noncomputable def rankOfKey {β : Type*} [LinearOrder β] (f : α → β) (a : α) : ℕ :=
  ((Finset.univ : Finset α).filter (fun b => f b < f a)).card

theorem rankOfKey_lt_iff {β : Type*} [LinearOrder β] (f : α → β)
    (_hf : Function.Injective f) {a b : α} :
    rankOfKey f a < rankOfKey f b ↔ f a < f b := by
  classical
  constructor
  · intro hlt
    by_contra hnot
    have hle : f b ≤ f a := le_of_not_gt hnot
    have hsub : (Finset.univ.filter (fun c => f c < f b)) ⊆
        (Finset.univ.filter (fun c => f c < f a)) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact lt_of_lt_of_le hc hle
    exact (not_le_of_gt hlt) (Finset.card_le_card hsub)
  · intro hlt
    have hssub : (Finset.univ.filter (fun c => f c < f a)) ⊂
        (Finset.univ.filter (fun c => f c < f b)) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact lt_trans hc hlt
      · intro heq
        have hmem : a ∈ Finset.univ.filter (fun c => f c < f b) := by
          simp [hlt]
        rw [← heq] at hmem
        simp at hmem
    exact Finset.card_lt_card hssub

theorem rankOfKey_injective {β : Type*} [LinearOrder β] (f : α → β)
    (hf : Function.Injective f) : Function.Injective (rankOfKey f) := by
  intro a b heq
  rcases lt_trichotomy (f a) (f b) with h | h | h
  · exact False.elim ((ne_of_lt ((rankOfKey_lt_iff f hf).mpr h)) heq)
  · exact hf h
  · exact False.elim ((ne_of_gt ((rankOfKey_lt_iff f hf).mpr h)) heq)

/-- Convert a `TwoSidedTrajectorySystem` into a `TwoOrderCrossingSystem`,
proving `order_swap_cross` from `TrajPath.two_sided_inversion_forces_divergence`. -/
noncomputable def toTwoOrderCrossingSystem
    (S : TwoSidedTrajectorySystem D Side α) : TwoOrderCrossingSystem D α where
  leftRank := rankOfKey (fun a => (S.leftPath a).key)
  rightRank := rankOfKey (fun a => (S.rightPath a).key)
  leftRank_injective := rankOfKey_injective _ S.leftKey_injective
  rightRank_injective := rankOfKey_injective _ S.rightKey_injective
  edge := S.edge
  order_swap_cross := by
    intro a b hL hR
    have hLkey : (S.leftPath a).key < (S.leftPath b).key :=
      (rankOfKey_lt_iff _ S.leftKey_injective).mp hL
    have hRkey : (S.rightPath b).key < (S.rightPath a).key :=
      (rankOfKey_lt_iff _ S.rightKey_injective).mp hR
    have hab : a ≠ b := by
      intro h; subst b
      exact TrajKey.lt_irrefl _ hLkey
    have hpos_ne : (S.rightPath a).headPos ≠ (S.rightPath b).headPos :=
      fun h => hab (S.start_pos_injective h)
    rcases lt_or_gt_of_ne hpos_ne with hlt | hgt
    · exact S.divergence_crosses_right a b hab
        (TrajPath.key_reversal_forces_divergence
          (S.rightPath a) (S.rightPath b)
          (S.same_right_side a b) hlt hRkey (S.right_compat a b hab))
    · have hgtL : (S.leftPath b).headPos < (S.leftPath a).headPos := by
        rwa [S.start_pos_eq a, S.start_pos_eq b]
      exact S.divergence_crosses_left a b hab
        (TrajPath.key_reversal_forces_divergence
          (S.leftPath b) (S.leftPath a)
          (S.same_left_side b a) hgtL hLkey (S.left_compat b a hab.symm))

end TwoSidedTrajectorySystem
end PSS.Topology

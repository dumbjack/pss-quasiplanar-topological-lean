module

public import PSS.Topology.CutFinitenessAndResources
public import Mathlib.Data.Finset.Sort

@[expose] public section

noncomputable section
namespace PSS.Topology

/-- A comparison of two finite traversals, aligned from the same cut.
The local geometry is supplied only at a potential order-reversing step.
The terminal letter is the boundary coordinate, and each preceding letter
is a lower/upper exit choice. -/
inductive AlignedWalk (Cross : Prop) :
    ℝ → ℝ → List ℝ → List ℝ → Prop
  | terminal (p q : ℝ) : AlignedWalk Cross p q [p] [q]
  | diverge (p q d e : ℝ) (u v : List ℝ) (hne : d ≠ e)
      (hlocal : p < q → e < d → Cross)
      (hlocal' : q < p → d < e → Cross) :
      AlignedWalk Cross p q (d :: u) (e :: v)
  | shared (p q p' q' d : ℝ) (u v : List ℝ) (hne : p' ≠ q')
      (hlocal : p < q → q' < p' → Cross)
      (hlocal' : q < p → p' < q' → Cross)
      (tail : AlignedWalk Cross p' q' u v) :
      AlignedWalk Cross p q (d :: u) (d :: v)

theorem AlignedWalk.word_order_of_no_cross {Cross : Prop}
    {p q : ℝ} {u v : List ℝ} (W : AlignedWalk Cross p q u v)
    (hn : ¬ Cross) (hp : p < q) : List.Lex (· < ·) u v := by
  induction W with
  | terminal p q => exact List.Lex.rel hp
  | diverge p q d e u v hne hloc hloc' =>
    rcases lt_or_gt_of_ne hne with h | h
    · exact List.Lex.rel h
    · exact False.elim (hn (hloc hp h))
  | shared p q p' q' d u v hne hloc hloc' tail ih =>
    rcases lt_or_gt_of_ne hne with h | h
    · exact List.Lex.cons (ih h)
    · exact False.elim (hn (hloc hp h))

theorem AlignedWalk.swap {Cross : Prop} {p q : ℝ} {u v : List ℝ}
    (W : AlignedWalk Cross p q u v) : AlignedWalk Cross q p v u := by
  induction W with
  | terminal p q => exact .terminal q p
  | diverge p q d e u v hne hloc hloc' =>
    exact .diverge q p e d v u hne.symm hloc' hloc
  | shared p q p' q' d u v hne hloc hloc' tail ih =>
    exact .shared q p q' p' d v u hne.symm hloc' hloc ih

/-- The two lexicographic orders cannot disagree if the initial points
are distinct and all locally reversed transitions force a crossing. -/
theorem aligned_walk_order_swap {Cross : Prop}
    {p q : ℝ} {l₁ l₂ r₁ r₂ : List ℝ}
    (hne : p ≠ q)
    (L : AlignedWalk Cross p q l₁ l₂)
    (R : AlignedWalk Cross p q r₁ r₂)
    (hl : List.Lex (· < ·) l₁ l₂)
    (hr : List.Lex (· < ·) r₂ r₁) : Cross := by
  by_contra hn
  rcases lt_or_gt_of_ne hne with h | h
  · have hh := R.word_order_of_no_cross hn h
    exact (lt_asymm (List.lex_lt.mp hh)) (List.lex_lt.mp hr)
  · have hh := L.swap.word_order_of_no_cross hn h
    exact (lt_asymm (List.lex_lt.mp hh)) (List.lex_lt.mp hl)

/-- A reversed local comparison witnessed by actual subarc geometry
forces a crossing of distinct graph edges. -/
theorem local_walk_cross_of_geometry {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (D : Drawing G) {e f : Edge G}
    (hne : e ≠ f) (P : LocalDiskCrosscutPair (D.curve e) (D.curve f)) :
    D.Crosses e f := D.crosses_of_localDiskCrosscutPair hne P

/-- A family of finite walk words with ranks encoding their lexicographic
orders. Alignment is the remaining geometric construction; the
order-swap property itself is derived, not a field. -/
structure WalkRankData {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (D : Drawing G) (α : Type*) where
  edge : α → Edge G
  coord : α → ℝ
  coord_injective : Function.Injective coord
  leftWord : α → List ℝ
  rightWord : α → List ℝ
  leftRank : α → ℕ
  rightRank : α → ℕ
  leftRank_injective : Function.Injective leftRank
  rightRank_injective : Function.Injective rightRank
  left_lex : ∀ a b, leftRank a < leftRank b →
    List.Lex (· < ·) (leftWord a) (leftWord b)
  right_lex : ∀ a b, rightRank a < rightRank b →
    List.Lex (· < ·) (rightWord a) (rightWord b)
  left_align : ∀ a b, a ≠ b →
    AlignedWalk (D.Crosses (edge a) (edge b)) (coord a) (coord b)
      (leftWord a) (leftWord b)
  right_align : ∀ a b, a ≠ b →
    AlignedWalk (D.Crosses (edge a) (edge b)) (coord a) (coord b)
      (rightWord a) (rightWord b)

def WalkRankData.toTwoOrder {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {D : Drawing G} {α : Type*}
    (W : WalkRankData D α) : TwoOrderCrossingSystem D α where
  leftRank := W.leftRank
  rightRank := W.rightRank
  leftRank_injective := W.leftRank_injective
  rightRank_injective := W.rightRank_injective
  edge := W.edge
  order_swap_cross := by
    intro a b hl hr
    have hne : a ≠ b := fun h => (ne_of_lt hl) (congrArg W.leftRank h)
    exact aligned_walk_order_swap (fun h => hne (W.coord_injective h))
      (W.left_align a b hne) (W.right_align a b hne)
      (W.left_lex a b hl) (W.right_lex b a hr)

end PSS.Topology

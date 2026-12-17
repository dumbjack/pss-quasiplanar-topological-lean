module

public import PSS.Topology.Basic

@[expose] public section

noncomputable section

namespace PSS
namespace Topology

open Drawing

/-- A finite set of crossing events on a triangulation edge, equipped with
two strict orders (encoded by injective natural-number ranks), together with
the graph edge represented by each event. -/
structure TwoOrderCrossingSystem {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (D : Drawing G) (α : Type*) where
  leftRank : α → ℕ
  rightRank : α → ℕ
  leftRank_injective : Function.Injective leftRank
  rightRank_injective : Function.Injective rightRank
  edge : α → Edge G
  order_swap_cross : ∀ a b,
    leftRank a < leftRank b →
    rightRank b < rightRank a →
    D.Crosses (edge a) (edge b)

namespace TwoOrderCrossingSystem

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}
variable {D : Drawing G} {α : Type*} (S : TwoOrderCrossingSystem D α)

/-- A decreasing subsequence of length k is increasing in the left order
and decreasing in the right order. -/
def HasDecreasingSequence (k : ℕ) : Prop :=
  ∃ f : Fin k → α,
    Function.Injective f ∧
    ∀ i j, i < j →
      S.leftRank (f i) < S.leftRank (f j) ∧
      S.rightRank (f j) < S.rightRank (f i)

/-- A k-quasiplanar drawing admits no decreasing sequence of length k
in any crossing-event order system satisfying the order-swap lemma. -/
theorem no_decreasing_sequence_of_quasiplanar
    {k : ℕ} (hQ : D.IsKQuasiplanar k) :
    ¬ S.HasDecreasingSequence k := by
  intro hseq
  rcases hseq with ⟨f, hf, hdec⟩
  have hedge_injective : Function.Injective (fun i => S.edge (f i)) := by
    intro i j hij
    by_contra hne
    have hcross : D.Crosses (S.edge (f i)) (S.edge (f j)) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact S.order_swap_cross (f i) (f j) (hdec i j hlt).1 (hdec i j hlt).2
      · exact D.crosses_symm
          (S.order_swap_cross (f j) (f i) (hdec j i hgt).1 (hdec j i hgt).2)
    exact hcross.1 hij
  have hfamily : D.HasCrossingFamily k := by
    refine ⟨fun i => S.edge (f i), hedge_injective, ?_⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact S.order_swap_cross (f i) (f j) (hdec i j hlt).1 (hdec i j hlt).2
    · exact D.crosses_symm
        (S.order_swap_cross (f j) (f i) (hdec j i hgt).1 (hdec j i hgt).2)
  exact hQ.2 hfamily

/-- An abstract Erdős–Szekeres rank certificate. Its rank strictly increases
whenever the two orders are inverted. The level sets are therefore increasing
subsequences in both orders. -/
structure ESDecomposition (k : ℕ) where
  height : α → Fin k
  height_increases_on_inversion : ∀ a b,
    S.leftRank a < S.leftRank b →
    S.rightRank b < S.rightRank a →
    height a < height b

theorem same_height_is_increasing (E : S.ESDecomposition k)
    {a b : α} (hleft : S.leftRank a < S.leftRank b)
    (hsame : E.height a = E.height b) :
    S.rightRank a < S.rightRank b := by
  have hab : a ≠ b := by
    intro h
    subst b
    exact (lt_irrefl _) hleft
  have hrank_ne : S.rightRank a ≠ S.rightRank b :=
    fun h => hab (S.rightRank_injective h)
  rcases lt_or_gt_of_ne hrank_ne with hright | hright
  · exact hright
  · have hheight := E.height_increases_on_inversion a b hleft hright
    have hcontra : E.height a < E.height a := by simpa [hsame] using hheight
    exact False.elim ((lt_irrefl (E.height a)) hcontra)

end TwoOrderCrossingSystem

end Topology
end PSS

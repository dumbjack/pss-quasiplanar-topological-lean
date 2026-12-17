module

public import PSS.Topology.TriangleWedgeCrossing
public import PSS.Topology.XMonotoneRecovery
public import PSS.Topology.CrossingOrders

@[expose] public section

noncomputable section
namespace PSS.Topology

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}

/-- A finite family of genuine edge subarcs traversing one triangle from `AC` to `AB`.
The two coordinates are the actual hit positions on the two sides.  The interval
separation field records the fact that distinct passages of one simple graph edge
come from disjoint traversal intervals. -/
structure TrianglePassageFamily (A B C : Point) (hd : triangleDet A B C ≠ 0)
    (D : Drawing G) (α : Type*) [Fintype α] where
  edge : α → Edge G
  startParam : α → ℝ
  finishParam : α → ℝ
  start_pos : ∀ x, 0 < startParam x
  start_lt_finish : ∀ x, startParam x < finishParam x
  finish_lt_one : ∀ x, finishParam x < 1
  start_mem : ∀ x, (D.curve (edge x)).toFun (startParam x) ∈ closedSegment A C
  finish_mem : ∀ x, (D.curve (edge x)).toFun (finishParam x) ∈ closedSegment A B
  start_ne_A : ∀ x, (D.curve (edge x)).toFun (startParam x) ≠ A
  start_ne_C : ∀ x, (D.curve (edge x)).toFun (startParam x) ≠ C
  finish_ne_A : ∀ x, (D.curve (edge x)).toFun (finishParam x) ≠ A
  finish_ne_B : ∀ x, (D.curve (edge x)).toFun (finishParam x) ≠ B
  inside : ∀ x, ∀ t ∈ Set.Ioo (startParam x) (finishParam x),
    (D.curve (edge x)).toFun t ∈ openTriangle A B C
  leftCoordinate_injective : Function.Injective (fun x =>
    (triangleChart A B C hd ((D.curve (edge x)).toFun (startParam x))).2)
  rightCoordinate_injective : Function.Injective (fun x =>
    (triangleChart A B C hd ((D.curve (edge x)).toFun (finishParam x))).1)
  disjoint_intervals_same_edge : ∀ x y, x ≠ y → edge x = edge y →
    finishParam x ≤ startParam y ∨ finishParam y ≤ startParam x

namespace TrianglePassageFamily

variable {A B C : Point} {hd : triangleDet A B C ≠ 0}
variable {D : Drawing G} {α : Type*} [Fintype α]
variable (P : TrianglePassageFamily A B C hd D α)

def leftCoordinate (x : α) : ℝ :=
  (triangleChart A B C hd ((D.curve (P.edge x)).toFun (P.startParam x))).2

def rightCoordinate (x : α) : ℝ :=
  (triangleChart A B C hd ((D.curve (P.edge x)).toFun (P.finishParam x))).1

/-- The two side coordinates of actual triangle passages induce the two-order
crossing system used by the successor-rank and charging lemmas.  Its crossing axiom
is proved from the topological alternating-path theorem, not postulated. -/
noncomputable def toTwoOrderCrossingSystem : TwoOrderCrossingSystem D α where
  leftRank := finiteOrderRankRecovery P.leftCoordinate
  rightRank := finiteOrderRankRecovery P.rightCoordinate
  leftRank_injective := finiteOrderRankRecovery_injective _ P.leftCoordinate_injective
  rightRank_injective := finiteOrderRankRecovery_injective _ P.rightCoordinate_injective
  edge := P.edge
  order_swap_cross := by
    intro x y hleft hright
    have hleftCoord : P.leftCoordinate x < P.leftCoordinate y :=
      (finiteOrderRankRecovery_lt_iff P.leftCoordinate P.leftCoordinate_injective).mp hleft
    have hrightCoord : P.rightCoordinate y < P.rightCoordinate x :=
      (finiteOrderRankRecovery_lt_iff P.rightCoordinate P.rightCoordinate_injective).mp hright
    obtain ⟨u, v, hu, hv, hmeet⟩ :=
      triangle_reversed_side_order_forces_interiorMeetWithin A B C hd
        (D.curve (P.edge x)) (D.curve (P.edge y))
        (P.startParam x) (P.finishParam x) (P.startParam y) (P.finishParam y)
        (P.start_pos x) (P.start_lt_finish x) (P.finish_lt_one x)
        (P.start_pos y) (P.start_lt_finish y) (P.finish_lt_one y)
        (P.start_mem x) (P.finish_mem x) (P.start_mem y) (P.finish_mem y)
        (P.start_ne_A x) (P.start_ne_C x) (P.finish_ne_A x) (P.finish_ne_B x)
        (P.start_ne_A y) (P.start_ne_C y) (P.finish_ne_A y) (P.finish_ne_B y)
        (P.inside x) (P.inside y) hleftCoord hrightCoord
    have hu0 : 0 < u := lt_trans (P.start_pos x) hu.1
    have hu1 : u < 1 := lt_trans hu.2 (P.finish_lt_one x)
    have hv0 : 0 < v := lt_trans (P.start_pos y) hv.1
    have hv1 : v < 1 := lt_trans hv.2 (P.finish_lt_one y)
    have hxy : x ≠ y := by
      intro h
      subst y
      exact (lt_irrefl _) hleftCoord
    have hedge : P.edge x ≠ P.edge y := by
      intro he
      have hparam : u = v := by
        have hmeet' : (D.curve (P.edge y)).toFun u =
            (D.curve (P.edge y)).toFun v := by
          rw [he] at hmeet
          exact hmeet
        exact (D.curve (P.edge y)).injective_on_unit
          (interiorParam_mem ⟨hu0, hu1⟩) (interiorParam_mem ⟨hv0, hv1⟩) hmeet'
      rcases P.disjoint_intervals_same_edge x y hxy he with hsep | hsep
      · have huv : u < v := lt_trans hu.2 (lt_of_le_of_lt hsep hv.1)
        exact (ne_of_lt huv) hparam
      · have hvu : v < u := lt_trans hv.2 (lt_of_le_of_lt hsep hu.1)
        exact (ne_of_lt hvu) hparam.symm
    exact ⟨hedge, ⟨u, v, ⟨hu0, hu1⟩, ⟨hv0, hv1⟩, hmeet⟩⟩

end TrianglePassageFamily
end PSS.Topology

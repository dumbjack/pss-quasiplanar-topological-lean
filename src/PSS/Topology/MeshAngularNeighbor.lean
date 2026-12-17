module

public import PSS.Topology.MeshEmptyWedgeTriangle

@[expose] public section

noncomputable section
namespace PSS.Topology

theorem triangleDet_mul_difference (A B K C Q : Point) :
    triangleDet K A Q * triangleDet A B C -
      triangleDet K A C * triangleDet A B Q =
      -triangleDet A B K * triangleDet A C Q := by
  unfold triangleDet
  ring

/-- Rational angular coordinate on the positive side of AB. Larger
values are closer to the positive ray AB. No angle branch cut. -/
def angularSlope (A B K Q : Point) : ℝ :=
  triangleDet K A Q / triangleDet A B Q

theorem angularSlope_lt_of_clockwise {A B K C Q : Point}
    (hK : 0 < triangleDet A B K)
    (hC : 0 < triangleDet A B C) (hQ : 0 < triangleDet A B Q)
    (hCQ : triangleDet A C Q < 0) :
    angularSlope A B K C < angularSlope A B K Q := by
  unfold angularSlope
  apply (div_lt_div_iff₀ hC hQ).mpr
  have h := triangleDet_mul_difference A B K C Q
  have hp := mul_pos_of_neg_of_neg (neg_neg_of_pos hK) hCQ
  linarith

theorem segment_enters_wedge_det {A B C Q z : Point}
    (hd : 0 < triangleDet A B C)
    (hz : z ∈ closedSegment A Q)
    (ho : z ∈ openTriangle A B C) :
    0 < triangleDet A B Q ∧ triangleDet A C Q < 0 := by
  obtain ⟨t,ht,rfl⟩ := hz
  have h := triangle_positive_dets_of_mem A B C _ hd ho
  rw [triangleDet_segmentPoint_affine,triangleDet_self_left,mul_zero,zero_add] at h
  have h₁ : 0 < triangleDet A B Q := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ht.1 hn)) h.1
  have h₂ := h.2.2
  rw [triangleDet_swap C A,triangleDet_segmentPoint_affine,
    triangleDet_self_left,mul_zero,zero_add] at h₂
  refine ⟨h₁,?_⟩
  by_contra! hn
  have hh := mul_nonneg ht.1 hn
  linarith

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

/-- If a selected directed side has any selected ray on its left at
the initial corner, a maximal rational angular slope provides a
genuine empty wedge. -/
theorem exists_adjacent_empty_wedge (M : Set (Set Point))
    (i j : Corner (V := V))
    (hij : i ≠ j)
    (hex : ∃ k : Corner (V := V), closedSegment (T.corner i) (T.corner k) ∈ M ∧
      0 < triangleDet (T.corner i) (T.corner j) (T.corner k)) :
    ∃ k : Corner (V := V), i ≠ k ∧ j ≠ k ∧
      0 < triangleDet (T.corner i) (T.corner j) (T.corner k) ∧
      closedSegment (T.corner i) (T.corner k) ∈ M ∧
      ∀ l : Corner (V := V), closedSegment (T.corner i) (T.corner l) ∈ M →
        Disjoint (closedSegment (T.corner i) (T.corner l))
          (openTriangle (T.corner i) (T.corner j) (T.corner k)) := by
  classical
  obtain ⟨K,hK,hKpos⟩ := hex
  let S : Finset (Corner (V := V)) := Finset.univ.filter fun l =>
    closedSegment (T.corner i) (T.corner l) ∈ M ∧
      0 < triangleDet (T.corner i) (T.corner j) (T.corner l)
  let slope := fun l : Corner (V := V) =>
    angularSlope (T.corner i) (T.corner j) (T.corner K) (T.corner l)
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image S slope
    ⟨K,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hK,hKpos⟩⟩
  obtain ⟨hkM,hkpos⟩ := (Finset.mem_filter.mp hk).2
  have hik : i ≠ k := by
    intro h
    rw [← h,triangleDet_self_left] at hkpos
    exact (lt_irrefl _) hkpos
  have hjk : j ≠ k := by
    intro h
    rw [← h,triangleDet_self_right] at hkpos
    exact (lt_irrefl _) hkpos
  refine ⟨k,hik,hjk,hkpos,hkM,?_⟩
  intro l hl
  apply Set.disjoint_left.mpr
  intro z hz ho
  obtain ⟨hpos,hneg⟩ := segment_enters_wedge_det hkpos hz ho
  have hlt := angularSlope_lt_of_clockwise hKpos hkpos hpos hneg
  exact (not_lt_of_ge (hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,hpos⟩))) hlt

/-- Construct a left-hand triangular face along a selected edge, from
the existence of any selected neighbor on that side. -/
theorem exists_left_triangle_of_neighbor (M : Set (Set Point))
    (hsub : M ⊆ T.candidateSegments)
    (hcompat : M.Pairwise T.sideCompatibility)
    (hsat : ∀ i j : Corner (V := V), i ≠ j →
      (∀ s ∈ M, closedSegment (T.corner i) (T.corner j) ≠ s →
        T.sideCompatibility (closedSegment (T.corner i) (T.corner j)) s) →
      closedSegment (T.corner i) (T.corner j) ∈ M)
    (i j : Corner (V := V)) (hij : i ≠ j)
    (hAB : closedSegment (T.corner i) (T.corner j) ∈ M)
    (hex : ∃ k : Corner (V := V), closedSegment (T.corner i) (T.corner k) ∈ M ∧
      0 < triangleDet (T.corner i) (T.corner j) (T.corner k)) :
    ∃ k : Corner (V := V), i ≠ k ∧ j ≠ k ∧
      0 < triangleDet (T.corner i) (T.corner j) (T.corner k) ∧
      closedSegment (T.corner i) (T.corner k) ∈ M ∧
      closedSegment (T.corner j) (T.corner k) ∈ M ∧
      ∀ s ∈ M, Disjoint s (openTriangle (T.corner i) (T.corner j) (T.corner k)) := by
  obtain ⟨k,hik,hjk,hpos,hAC,hW⟩ := T.exists_adjacent_empty_wedge M i j hij hex
  obtain ⟨hBC,hno⟩ := T.empty_selected_wedge_triangle M hsub hcompat hsat
    i j k hij hjk hik hAB hAC hW
  exact ⟨k,hik,hjk,hpos,hAC,hBC,hno⟩

end GenericTriangleSystem
end PSS.Topology

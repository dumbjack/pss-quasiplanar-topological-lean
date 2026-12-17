module

public import PSS.Topology.TriangleDivergenceCrossing

@[expose] public section

noncomputable section
namespace PSS.Topology

/-- Reverse the parametrization of a topological arc on `[0, 1]`. -/
def reverseArc (a : Arc) : Arc where
  toFun t := a.toFun (1 - t)
  continuous_toFun := a.continuous_toFun.comp (by fun_prop)
  injective_on_unit := by
    intro s hs t ht h
    have hs' : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have heq := a.injective_on_unit hs' ht' h
    linarith

@[simp] theorem reverseArc_toFun (a : Arc) (t : ℝ) :
    (reverseArc a).toFun t = a.toFun (1 - t) := rfl

theorem triangleDet_swap_AB (A B C : Point) :
    triangleDet B A C = -triangleDet A B C := by
  simp [triangleDet]; ring

theorem triangleChart_swap_AB (A B C P : Point) (hd : triangleDet A B C ≠ 0) :
    triangleChart B A C (by rw [triangleDet_swap_AB]; exact neg_ne_zero.mpr hd) P =
      (1 - (triangleChart A B C hd P).1 - (triangleChart A B C hd P).2,
       (triangleChart A B C hd P).2) := by
  change triangleCoordinates B A C P =
    (1 - (triangleCoordinates A B C P).1 - (triangleCoordinates A B C P).2,
     (triangleCoordinates A B C P).2)
  have hd_eq : triangleDet B A C = -triangleDet A B C := triangleDet_swap_AB A B C
  apply Prod.ext
  · simp only [triangleCoordinates, hd_eq, div_neg]
    field_simp [hd]; unfold triangleDet; ring
  · simp only [triangleCoordinates, hd_eq, div_neg]
    field_simp [hd]; ring

theorem openTriangle_swap_AB (A B C : Point) (hd : triangleDet A B C ≠ 0) :
    openTriangle B A C = openTriangle A B C := by
  have hdB : triangleDet B A C ≠ 0 := by rw [triangleDet_swap_AB]; exact neg_ne_zero.mpr hd
  ext P
  rw [mem_openTriangle_iff_chart B A C P hdB, mem_openTriangle_iff_chart A B C P hd,
      triangleChart_swap_AB A B C P hd]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, h2, by linarith⟩

/-- Divergence case `(0, 0)`: both arcs enter `AB` with `x_a < x_b` and exit
through the left side `AC` in reversed order `y_b < y_a`. -/
theorem triangle_AB_to_AC_reversed_meet
    (A B C : Point) (hd : triangleDet A B C ≠ 0)
    (a b : Arc) (a₀ a₁ b₀ b₁ : ℝ)
    (ha₀ : 0 < a₀) (ha₀₁ : a₀ < a₁) (ha₁ : a₁ < 1)
    (hb₀ : 0 < b₀) (hb₀₁ : b₀ < b₁) (hb₁ : b₁ < 1)
    (haStart : a.toFun a₀ ∈ closedSegment A B)
    (haFinish : a.toFun a₁ ∈ closedSegment A C)
    (hbStart : b.toFun b₀ ∈ closedSegment A B)
    (hbFinish : b.toFun b₁ ∈ closedSegment A C)
    (haStartA : a.toFun a₀ ≠ A) (haStartB : a.toFun a₀ ≠ B)
    (haFinishA : a.toFun a₁ ≠ A) (haFinishC : a.toFun a₁ ≠ C)
    (hbStartA : b.toFun b₀ ≠ A) (hbStartB : b.toFun b₀ ≠ B)
    (hbFinishA : b.toFun b₁ ≠ A) (hbFinishC : b.toFun b₁ ≠ C)
    (haInside : ∀ t ∈ Set.Ioo a₀ a₁, a.toFun t ∈ openTriangle A B C)
    (hbInside : ∀ t ∈ Set.Ioo b₀ b₁, b.toFun t ∈ openTriangle A B C)
    (hOrder : (triangleChart A B C hd (a.toFun a₀)).1 <
      (triangleChart A B C hd (b.toFun b₀)).1)
    (hExit : (triangleChart A B C hd (b.toFun b₁)).2 <
      (triangleChart A B C hd (a.toFun a₁)).2) :
    ∃ u v, u ∈ Set.Ioo a₀ a₁ ∧ v ∈ Set.Ioo b₀ b₁ ∧ a.toFun u = b.toFun v := by
  obtain ⟨u', v', hu', hv', heq⟩ := triangle_reversed_side_order_forces_interiorMeetWithin
    A B C hd (reverseArc b) (reverseArc a) (1 - b₁) (1 - b₀) (1 - a₁) (1 - a₀)
    (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
    (by simpa using hbFinish) (by simpa using hbStart)
    (by simpa using haFinish) (by simpa using haStart)
    (by simpa using hbFinishA) (by simpa using hbFinishC)
    (by simpa using hbStartA) (by simpa using hbStartB)
    (by simpa using haFinishA) (by simpa using haFinishC)
    (by simpa using haStartA) (by simpa using haStartB)
    (fun t ht => hbInside (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht => haInside (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (by simpa using hExit) (by simpa using hOrder)
  exact ⟨1 - v', 1 - u',
    ⟨by linarith [hv'.2], by linarith [hv'.1]⟩,
    ⟨by linarith [hu'.2], by linarith [hu'.1]⟩,
    heq.symm⟩

/-- Divergence case `(2, 2)`: both arcs enter `AB` with `x_a < x_b` and exit
through the right side `BC` in order `y_a < y_b`. -/
theorem triangle_AB_to_BC_reversed_meet
    (A B C : Point) (hd : triangleDet A B C ≠ 0)
    (a b : Arc) (a₀ a₁ b₀ b₁ : ℝ)
    (ha₀ : 0 < a₀) (ha₀₁ : a₀ < a₁) (ha₁ : a₁ < 1)
    (hb₀ : 0 < b₀) (hb₀₁ : b₀ < b₁) (hb₁ : b₁ < 1)
    (haStart : a.toFun a₀ ∈ closedSegment A B)
    (haFinish : a.toFun a₁ ∈ closedSegment B C)
    (hbStart : b.toFun b₀ ∈ closedSegment A B)
    (hbFinish : b.toFun b₁ ∈ closedSegment B C)
    (haStartA : a.toFun a₀ ≠ A) (haStartB : a.toFun a₀ ≠ B)
    (haFinishB : a.toFun a₁ ≠ B) (haFinishC : a.toFun a₁ ≠ C)
    (hbStartA : b.toFun b₀ ≠ A) (hbStartB : b.toFun b₀ ≠ B)
    (hbFinishB : b.toFun b₁ ≠ B) (hbFinishC : b.toFun b₁ ≠ C)
    (haInside : ∀ t ∈ Set.Ioo a₀ a₁, a.toFun t ∈ openTriangle A B C)
    (hbInside : ∀ t ∈ Set.Ioo b₀ b₁, b.toFun t ∈ openTriangle A B C)
    (hOrder : (triangleChart A B C hd (a.toFun a₀)).1 <
      (triangleChart A B C hd (b.toFun b₀)).1)
    (hExit : (triangleChart A B C hd (a.toFun a₁)).2 <
      (triangleChart A B C hd (b.toFun b₁)).2) :
    ∃ u v, u ∈ Set.Ioo a₀ a₁ ∧ v ∈ Set.Ioo b₀ b₁ ∧ a.toFun u = b.toFun v := by
  have hdB : triangleDet B A C ≠ 0 := by rw [triangleDet_swap_AB]; exact neg_ne_zero.mpr hd
  have hAB : closedSegment A B = closedSegment B A := closedSegment_symm A B
  have htri : openTriangle A B C = openTriangle B A C := (openTriangle_swap_AB A B C hd).symm
  have hya : (triangleChart B A C hdB (a.toFun a₁)).2 =
      (triangleChart A B C hd (a.toFun a₁)).2 := by
    rw [triangleChart_swap_AB A B C _ hd]
  have hyb : (triangleChart B A C hdB (b.toFun b₁)).2 =
      (triangleChart A B C hd (b.toFun b₁)).2 := by
    rw [triangleChart_swap_AB A B C _ hd]
  have hxa0 : (triangleChart A B C hd (a.toFun a₀)).2 = 0 :=
    (triangleChart_sideAB A B C hd haStart).1
  have hxb0 : (triangleChart A B C hd (b.toFun b₀)).2 = 0 :=
    (triangleChart_sideAB A B C hd hbStart).1
  have hxaB : (triangleChart B A C hdB (a.toFun a₀)).1 =
      1 - (triangleChart A B C hd (a.toFun a₀)).1 := by
    rw [triangleChart_swap_AB A B C _ hd, hxa0]; ring
  have hxbB : (triangleChart B A C hdB (b.toFun b₀)).1 =
      1 - (triangleChart A B C hd (b.toFun b₀)).1 := by
    rw [triangleChart_swap_AB A B C _ hd, hxb0]; ring
  obtain ⟨u', v', hu', hv', heq⟩ := triangle_reversed_side_order_forces_interiorMeetWithin
    B A C hdB (reverseArc a) (reverseArc b) (1 - a₁) (1 - a₀) (1 - b₁) (1 - b₀)
    (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
    (by simpa using haFinish) (by simpa [hAB] using haStart)
    (by simpa using hbFinish) (by simpa [hAB] using hbStart)
    (by simpa using haFinishB) (by simpa using haFinishC)
    (by simpa using haStartB) (by simpa using haStartA)
    (by simpa using hbFinishB) (by simpa using hbFinishC)
    (by simpa using hbStartB) (by simpa using hbStartA)
    (fun t ht => by rw [← htri]; exact haInside (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht => by rw [← htri]; exact hbInside (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (by simpa [hya, hyb] using hExit)
    (by simpa [hxaB, hxbB] using by linarith : (triangleChart B A C hdB ((reverseArc b).toFun (1 - b₀))).1 <
      (triangleChart B A C hdB ((reverseArc a).toFun (1 - a₀))).1)
  exact ⟨1 - u', 1 - v',
    ⟨by linarith [hu'.2], by linarith [hu'.1]⟩,
    ⟨by linarith [hv'.2], by linarith [hv'.1]⟩,
    heq⟩

end PSS.Topology

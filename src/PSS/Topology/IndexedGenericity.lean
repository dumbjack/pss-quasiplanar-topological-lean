module

public import PSS.Topology.VertexTriangleSystem

@[expose] public section
noncomputable section
namespace PSS.Topology

theorem triangleDet_swap_last (x y z : Point) :
    triangleDet x y z = -triangleDet x z y := by
  unfold triangleDet
  ring

theorem triangleDet_reverse (x y z : Point) :
    triangleDet x y z = -triangleDet z y x := by
  unfold triangleDet
  ring

/-- The ordered natural-index genericity construction also handles
arbitrary orderings of a triple of distinct indices. -/
theorem triangleDet_ne_of_ordered_triples (f : ℕ → Point) (n : ℕ)
    (h : ∀ i j k, i < j → j < k → k < n → triangleDet (f i) (f j) (f k) ≠ 0)
    (i j k : ℕ) (hi : i < n) (hj : j < n) (hk : k < n)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    triangleDet (f i) (f j) (f k) ≠ 0 := by
  rcases lt_or_gt_of_ne hij with hij' | hij'
  · rcases lt_or_gt_of_ne hjk with hjk' | hjk'
    · exact h i j k hij' hjk' hk
    · rcases lt_or_gt_of_ne hik with hik' | hik'
      · rw [triangleDet_swap_last]
        exact neg_ne_zero.mpr (h i k j hik' hjk' hj)
      · rw [← triangleDet_cyclic (f k) (f i) (f j)]
        exact h k i j hik' hij' hj
  · rcases lt_or_gt_of_ne hik with hik' | hik'
    · rw [triangleDet_swap]
      exact neg_ne_zero.mpr (h j i k hij' hik' hk)
    · rcases lt_or_gt_of_ne hjk with hjk' | hjk'
      · rw [triangleDet_cyclic]
        exact h j k i hjk' hik' hi
      · rw [triangleDet_reverse]
        exact neg_ne_zero.mpr (h k j i hjk' hij' hi)

/-- Finite indexed version of simultaneous generic perturbation,
with no ordering assumptions on indices in the conclusions. -/
theorem exists_generic_points_in_balls {I : Type*} [Fintype I]
    (F : Set Point) (hF : F.Finite)
    (p : I → Point) (r : I → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ f : I → Point,
      (∀ i, f i ∈ Metric.ball (p i) (r i)) ∧
      (∀ i, f i ∉ F) ∧ Function.Injective f ∧
      (∀ i j, i ≠ j → ∀ z ∈ F, triangleDet (f i) (f j) z ≠ 0) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → triangleDet (f i) (f j) (f k) ≠ 0) ∧
      (∀ i, ∀ x ∈ F, ∀ y ∈ F, x ≠ y → triangleDet x y (f i) ≠ 0) := by
  classical
  let N := Fintype.card I
  let E := Fintype.equivFin I
  let p' : ℕ → Point := fun j => if h : j < N then p (E.symm ⟨j,h⟩) else 0
  let r' : ℕ → ℝ := fun j => if h : j < N then r (E.symm ⟨j,h⟩) else 1
  have hr' (j : ℕ) : 0 < r' j := by
    unfold r'
    split
    · exact hr _
    · norm_num
  obtain ⟨g,hball,havoid,hinj,hpair,htriple,hforbid⟩ :=
    exists_generic_mesh_vertices F hF p' r' hr' N
  let f : I → Point := fun i => g (E i).val
  have hidx (i : I) : (E i).val < N := (E i).isLt
  have hne (i j : I) (h : i ≠ j) : (E i).val ≠ (E j).val :=
    fun he => h (E.injective (Fin.ext he))
  refine ⟨f,?_,fun i => havoid _ (hidx i),?_,?_,?_,?_⟩
  · intro i
    have h := hball _ (hidx i)
    simpa [p',r',hidx i] using h
  · intro i j he
    by_contra hn
    rcases lt_or_gt_of_ne (hne i j hn) with h | h
    · exact hinj _ _ h (hidx j) he
    · exact hinj _ _ h (hidx i) he.symm
  · intro i j hij z hz
    rcases lt_or_gt_of_ne (hne i j hij) with h | h
    · exact hpair _ _ h (hidx j) z hz
    · change triangleDet (g (E i).val) (g (E j).val) z ≠ 0
      rw [triangleDet_swap]
      exact neg_ne_zero.mpr (hpair _ _ h (hidx i) z hz)
  · intro i j k hij hjk hik
    exact triangleDet_ne_of_ordered_triples g N htriple _ _ _
      (hidx i) (hidx j) (hidx k) (hne i j hij) (hne j k hjk) (hne i k hik)
  · intro i x hx y hy hxy
    exact hforbid _ (hidx i) x hx y hy hxy

end PSS.Topology

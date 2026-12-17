module

public import PSS.Topology.GenericPolygonalMesh

@[expose] public section

noncomputable section
namespace PSS.Topology

/-- In every open ball one can avoid finitely many points and finitely
many proper affine lines. The proof selects two coordinates using the
infinitude of real intervals, with no genericity axiom. -/
theorem exists_point_avoiding_affine_lines {L : Type*} [Finite L]
    (a b c : L → ℝ) (hproper : ∀ i, a i ≠ 0 ∨ b i ≠ 0)
    (F : Set Point) (hF : F.Finite) (p : Point) (r : ℝ) (hr : 0 < r) :
    ∃ q ∈ Metric.ball p r, q ∉ F ∧ ∀ i, a i*q.1+b i*q.2+c i ≠ 0 := by
  let X : Set ℝ := Prod.fst '' F ∪ Set.range (fun i => -c i/a i)
  have hX : X.Finite := (hF.image _).union (Set.finite_range _)
  obtain ⟨x,hx,hxX⟩ := ((Set.Ioo_infinite (show p.1-r < p.1+r by linarith)).diff hX).nonempty
  let Y : Set ℝ := Set.range (fun i => (-c i-a i*x)/b i)
  have hY : Y.Finite := Set.finite_range _
  obtain ⟨y,hy,hyY⟩ := ((Set.Ioo_infinite (show p.2-r < p.2+r by linarith)).diff hY).nonempty
  refine ⟨(x,y),?_,?_,?_⟩
  · rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    constructor
    · exact abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    · exact abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · intro h
    exact hxX (Or.inl ⟨(x,y),h,rfl⟩)
  · intro i he
    by_cases hb : b i = 0
    · have ha := (hproper i).resolve_right (not_not.mpr hb)
      apply hxX
      right
      refine ⟨i,?_⟩
      apply (div_eq_iff ha).mpr
      simp only [hb,zero_mul,add_zero] at he
      linarith
    · apply hyY
      refine ⟨i,?_⟩
      apply (div_eq_iff hb).mpr
      linarith

theorem exists_point_avoiding_lines {L : Type*} [Finite L]
    (A B : L → Point) (hne : ∀ i, A i ≠ B i)
    (F : Set Point) (hF : F.Finite) (p : Point) (r : ℝ) (hr : 0 < r) :
    ∃ q ∈ Metric.ball p r, q ∉ F ∧ ∀ i, triangleDet (A i) (B i) q ≠ 0 := by
  let a : L → ℝ := fun i => -( (B i).2-(A i).2)
  let b : L → ℝ := fun i => (B i).1-(A i).1
  let c : L → ℝ := fun i => ((B i).2-(A i).2)*(A i).1-((B i).1-(A i).1)*(A i).2
  have hproper : ∀ i, a i ≠ 0 ∨ b i ≠ 0 := by
    intro i
    by_contra! h
    apply hne i
    apply Prod.ext
    · dsimp [b] at h
      linarith [h.2]
    · dsimp [a] at h
      linarith [h.1]
  obtain ⟨q,hq,hqF,hqL⟩ := exists_point_avoiding_affine_lines a b c hproper F hF p r hr
  refine ⟨q,hq,hqF,fun i he => hqL i ?_⟩
  dsimp [a,b,c]
  unfold triangleDet at he
  linarith

theorem triangleDet_cyclic (x y z : Point) :
    triangleDet x y z = triangleDet y z x := by
  unfold triangleDet
  ring

theorem triangleDet_swap (x y z : Point) :
    triangleDet x y z = -triangleDet y x z := by
  unfold triangleDet
  ring

/-- A new point can be added to a finite point set in an arbitrary
neighborhood while avoiding all points and lines determined by that
set. Additional finite sets of forbidden points/lines are allowed. -/
theorem exists_point_avoiding_finite_pair_lines (S F : Set Point)
    (hS : S.Finite) (hF : F.Finite) (p : Point) (r : ℝ) (hr : 0 < r) :
    ∃ q ∈ Metric.ball p r, q ∉ S ∪ F ∧
      ∀ x ∈ S, ∀ y ∈ S ∪ F, x ≠ y → triangleDet x y q ≠ 0 := by
  classical
  let I := {k : (↥S) × (↥(S ∪ F : Set Point)) // k.1.val ≠ k.2.val}
  letI : Finite S := hS
  letI : Finite (S ∪ F : Set Point) := hS.union hF
  letI : Finite I := by dsimp [I]; infer_instance
  let A : I → Point := fun k => k.val.1.val
  let B : I → Point := fun k => k.val.2.val
  obtain ⟨q,hq,hqF,hL⟩ := exists_point_avoiding_lines A B (fun k => k.property)
    (S ∪ F) (hS.union hF) p r hr
  exact ⟨q,hq,hqF,fun x hx y hy hne => hL ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,hne⟩⟩


/-- Independently perturb a finite sequence of prospective mesh
vertices. The selected vertices are distinct, avoid the forbidden
points and their pair-lines, and no line through two selected vertices
contains a forbidden point or a third selected vertex. -/
theorem exists_generic_mesh_vertices (F : Set Point) (hF : F.Finite)
    (p : ℕ → Point) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) :
    ∀ n : ℕ, ∃ f : ℕ → Point,
      (∀ i < n, f i ∈ Metric.ball (p i) (r i)) ∧
      (∀ i < n, f i ∉ F) ∧
      (∀ i j, i < j → j < n → f i ≠ f j) ∧
      (∀ i j, i < j → j < n → ∀ z ∈ F, triangleDet (f i) (f j) z ≠ 0) ∧
      (∀ i j k, i < j → j < k → k < n → triangleDet (f i) (f j) (f k) ≠ 0) ∧
      (∀ i < n, ∀ x ∈ F, ∀ y ∈ F, x ≠ y → triangleDet x y (f i) ≠ 0) := by
  intro n
  induction n with
  | zero =>
    refine ⟨p,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega
  | succ n ih =>
    obtain ⟨f,hball,havoid,hinj,hpair,htriple,hforbid⟩ := ih
    let S : Set Point := f '' Set.Iio n ∪ F
    have hS : S.Finite := ((Set.finite_Iio n).image f).union hF
    obtain ⟨q,hq,hqS,hqL⟩ := exists_point_avoiding_finite_pair_lines S ∅ hS
      Set.finite_empty (p n) (r n) (hr n)
    have hq' : q ∉ S := fun h => hqS (Or.inl h)
    have hfS (i : ℕ) (hi : i < n) : f i ∈ S := Or.inl ⟨i,hi,rfl⟩
    have hzS (z : Point) (hz : z ∈ F) : z ∈ S := Or.inr hz
    have hnew (x y : Point) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
        triangleDet x y q ≠ 0 := hqL x hx y (Or.inl hy) hne
    let g : ℕ → Point := fun i => if i = n then q else f i
    have gn : g n = q := by simp [g]
    have gold (i : ℕ) (hi : i < n) : g i = f i := by simp [g,hi.ne]
    refine ⟨g,?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      by_cases he : i = n
      · subst i; rw [gn]; exact hq
      · have hi' : i < n := by omega
        rw [gold i hi']; exact hball i hi'
    · intro i hi
      by_cases he : i = n
      · subst i; rw [gn]; exact fun h => hq' (hzS _ h)
      · have hi' : i < n := by omega
        rw [gold i hi']; exact havoid i hi'
    · intro i j hij hj
      have hi' : i < n := by omega
      rw [gold i hi']
      by_cases he : j = n
      · subst j; rw [gn]; exact fun h => hq' (h ▸ hfS i hi')
      · have hj' : j < n := by omega
        rw [gold j hj']; exact hinj i j hij hj'
    · intro i j hij hj z hz
      have hi' : i < n := by omega
      rw [gold i hi']
      by_cases he : j = n
      · subst j
        rw [gn,← triangleDet_cyclic z (f i) q]
        exact hnew z (f i) (hzS z hz) (hfS i hi') (fun he => havoid i hi' (he ▸ hz))
      · have hj' : j < n := by omega
        rw [gold j hj']; exact hpair i j hij hj' z hz
    · intro i j k hij hjk hk
      have hi' : i < n := by omega
      have hj' : j < n := by omega
      rw [gold i hi',gold j hj']
      by_cases he : k = n
      · subst k; rw [gn]
        exact hnew (f i) (f j) (hfS i hi') (hfS j hj') (hinj i j hij hj')
      · have hk' : k < n := by omega
        rw [gold k hk']; exact htriple i j k hij hjk hk'
    · intro i hi x hx y hy hne
      by_cases he : i = n
      · subst i; rw [gn]
        exact hnew x y (hzS x hx) (hzS y hy) hne
      · have hi' : i < n := by omega
        rw [gold i hi']; exact hforbid i hi' x hx y hy hne

end PSS.Topology

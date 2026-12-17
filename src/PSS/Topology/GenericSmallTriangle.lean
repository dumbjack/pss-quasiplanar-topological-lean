module

public import PSS.Topology.TriangleRayExit

@[expose] public section

noncomputable section
namespace PSS.Topology

theorem triangleDet_chart_coordinates (A B C z : Point) (hd : triangleDet A B C ≠ 0) :
    (triangleChart A B C hd z).1 = triangleDet C A z / triangleDet A B C ∧
    (triangleChart A B C hd z).2 = triangleDet A B z / triangleDet A B C ∧
    1 - (triangleChart A B C hd z).1 - (triangleChart A B C hd z).2 =
      triangleDet B C z / triangleDet A B C := by
  change ((z.1-A.1)*(C.2-A.2)-(z.2-A.2)*(C.1-A.1))/triangleDet A B C = _ ∧
    triangleDet A B z / triangleDet A B C = _ ∧
    1 - ((z.1-A.1)*(C.2-A.2)-(z.2-A.2)*(C.1-A.1))/triangleDet A B C -
      triangleDet A B z / triangleDet A B C = _
  refine ⟨?_,rfl,?_⟩
  · congr 1
    unfold triangleDet
    ring
  · field_simp [hd]
    unfold triangleDet
    ring

theorem mem_openTriangle_of_positive_dets (A B C z : Point)
    (hd : 0 < triangleDet A B C)
    (hAB : 0 < triangleDet A B z) (hBC : 0 < triangleDet B C z)
    (hCA : 0 < triangleDet C A z) :
    z ∈ openTriangle A B C := by
  have h := triangleDet_chart_coordinates A B C z hd.ne'
  apply (mem_openTriangle_iff_chart A B C z hd.ne').mpr
  refine ⟨by rw [h.1]; exact div_pos hCA hd,
    by rw [h.2.1]; exact div_pos hAB hd,?_⟩
  have hp := div_pos hBC hd
  rw [← h.2.2] at hp
  linarith

theorem closedTriangle_subset_closedBall (A B C v : Point)
    (hd : triangleDet A B C ≠ 0) (r : ℝ)
    (hA : A ∈ Metric.closedBall v r) (hB : B ∈ Metric.closedBall v r)
    (hC : C ∈ Metric.closedBall v r) :
    closedTriangle A B C hd ⊆ Metric.closedBall v r := by
  intro z hz
  let φ := triangleChart A B C hd
  let u := φ z
  have h₁ : 0 ≤ u.1 := hz.1
  have h₂ : 0 ≤ u.2 := hz.2.1
  have h₃ : 0 ≤ 1-u.1-u.2 := by linarith [hz.2.2]
  have he : φ.symm u = z := φ.symm_apply_apply z
  have he' : (1-u.1-u.2) • A + u.1 • B + u.2 • C = z := by
    rw [← he]
    change (1-u.1-u.2) • A + u.1 • B + u.2 • C = triangleCoordinatesInv A B C u
    apply Prod.ext <;> simp [triangleCoordinatesInv] <;> ring
  have hconv := convex_closedBall v r
  by_cases hsum : u.1+u.2 = 0
  · have h0 : u.1 = 0 := by linarith
    have h0' : u.2 = 0 := by linarith
    rw [h0,h0'] at he'
    simp at he'
    exact he' ▸ hA
  · have hp : 0 < u.1+u.2 := lt_of_le_of_ne (add_nonneg h₁ h₂) (Ne.symm hsum)
    have hq₁ : 0 ≤ u.1/(u.1+u.2) := div_nonneg h₁ hp.le
    have hq₂ : 0 ≤ u.2/(u.1+u.2) := div_nonneg h₂ hp.le
    have hqsum : u.1/(u.1+u.2)+u.2/(u.1+u.2) = 1 := by
      rw [← add_div,div_self hsum]
    have hm := hconv hB hC hq₁ hq₂ hqsum
    have hm' := hconv hA hm h₃ hp.le (show 1-u.1-u.2+(u.1+u.2)=1 by ring)
    have hE : (1-u.1-u.2) • A +
        (u.1+u.2) • ((u.1/(u.1+u.2)) • B+(u.2/(u.1+u.2)) • C) = z := by
      rw [← he']
      rw [smul_add,smul_smul,smul_smul]
      rw [show (u.1+u.2)*(u.1/(u.1+u.2)) = u.1 by field_simp [hsum],
        show (u.1+u.2)*(u.2/(u.1+u.2)) = u.2 by field_simp [hsum],add_assoc]
    exact hE ▸ hm'

/-- The three corner locations can be chosen arbitrarily close to a
vertex, so the vertex is strictly enclosed, and all corner-pair
supporting lines avoid an arbitrary finite forbidden set. Corners
also avoid every line determined by two distinct forbidden points. -/
theorem exists_generic_small_triangle (v : Point) (r : ℝ) (hr : 0 < r)
    (F : Set Point) (hF : F.Finite) :
    ∃ A B C : Point, ∃ hd : 0 < triangleDet A B C,
      v ∈ openTriangle A B C ∧
      closedTriangle A B C hd.ne' ⊆ Metric.closedBall v r ∧
      A ∉ F ∧ B ∉ F ∧ C ∉ F ∧
      (∀ z ∈ F, triangleDet A B z ≠ 0 ∧ triangleDet B C z ≠ 0 ∧ triangleDet C A z ≠ 0) ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y →
        triangleDet x y A ≠ 0 ∧ triangleDet x y B ≠ 0 ∧ triangleDet x y C ≠ 0) := by
  let d := r/4
  have hd : 0 < d := by dsimp [d]; positivity
  let A₀ : Point := (v.1-d,v.2-d)
  let B₀ : Point := (v.1+d,v.2-d)
  let C₀ : Point := (v.1,v.2+d)
  let U : Set (Point × Point × Point) :=
    {p | 0 < triangleDet p.1 p.2.1 p.2.2 ∧
      0 < triangleDet p.1 p.2.1 v ∧
      0 < triangleDet p.2.1 p.2.2 v ∧ 0 < triangleDet p.2.2 p.1 v}
  have hU : IsOpen U := by
    have h₁ : Continuous (fun p : Point × Point × Point => triangleDet p.1 p.2.1 p.2.2) := by
      unfold triangleDet; fun_prop
    have h₂ : Continuous (fun p : Point × Point × Point => triangleDet p.1 p.2.1 v) := by
      unfold triangleDet; fun_prop
    have h₃ : Continuous (fun p : Point × Point × Point => triangleDet p.2.1 p.2.2 v) := by
      unfold triangleDet; fun_prop
    have h₄ : Continuous (fun p : Point × Point × Point => triangleDet p.2.2 p.1 v) := by
      unfold triangleDet; fun_prop
    exact (isOpen_lt (f := fun _ : Point × Point × Point => (0:ℝ)) continuous_const h₁).inter
      ((isOpen_lt (f := fun _ : Point × Point × Point => (0:ℝ)) continuous_const h₂).inter
      ((isOpen_lt (f := fun _ : Point × Point × Point => (0:ℝ)) continuous_const h₃).inter (isOpen_lt (f := fun _ : Point × Point × Point => (0:ℝ)) continuous_const h₄)))
  have hU₀ : (A₀,B₀,C₀) ∈ U := by
    change 0 < triangleDet A₀ B₀ C₀ ∧ 0 < triangleDet A₀ B₀ v ∧
      0 < triangleDet B₀ C₀ v ∧ 0 < triangleDet C₀ A₀ v
    have hp : 0 < d*d := mul_pos hd hd
    dsimp [A₀,B₀,C₀,triangleDet]
    exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩
  obtain ⟨ε,hε,hUsub⟩ := Metric.isOpen_iff.mp hU _ hU₀
  let ρ := min ε d
  have hρ : 0 < ρ := lt_min hε hd
  let p : ℕ → Point := fun i => if i=0 then A₀ else if i=1 then B₀ else C₀
  obtain ⟨f,hball,havoid,hinj,hpair,htriple,hforbid⟩ :=
    exists_generic_mesh_vertices F hF p (fun _ => ρ) (fun _ => hρ) 3
  let A := f 0
  let B := f 1
  let C := f 2
  have ha : dist A A₀ < ρ := by simpa [A,p,Metric.mem_ball] using hball 0 (by omega)
  have hb : dist B B₀ < ρ := by simpa [B,p,Metric.mem_ball] using hball 1 (by omega)
  have hc : dist C C₀ < ρ := by simpa [C,p,Metric.mem_ball] using hball 2 (by omega)
  have hρe : ρ ≤ ε := min_le_left _ _
  have hρd : ρ ≤ d := min_le_right _ _
  have hgood : (A,B,C) ∈ U := hUsub (Metric.mem_ball.mpr (by
    change max (dist A A₀) (max (dist B B₀) (dist C C₀)) < ε
    exact max_lt (ha.trans_le hρe) (max_lt (hb.trans_le hρe) (hc.trans_le hρe))))
  have hgood' : 0 < triangleDet A B C ∧ 0 < triangleDet A B v ∧
      0 < triangleDet B C v ∧ 0 < triangleDet C A v := hgood
  have ha0 : dist A₀ v = d := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    change max |v.1-d-v.1| |v.2-d-v.2| = d
    rw [show v.1-d-v.1 = -d by ring,show v.2-d-v.2 = -d by ring,abs_neg,abs_of_pos hd,max_self]
  have hb0 : dist B₀ v = d := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    change max |v.1+d-v.1| |v.2-d-v.2| = d
    rw [show v.1+d-v.1 = d by ring,show v.2-d-v.2 = -d by ring,abs_neg,abs_of_pos hd,max_self]
  have hc0 : dist C₀ v = d := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    change max |v.1-v.1| |v.2+d-v.2| = d
    rw [sub_self,show v.2+d-v.2=d by ring,abs_zero,abs_of_pos hd,max_eq_right hd.le]
  have hAm : A ∈ Metric.closedBall v r := by
    apply Metric.mem_closedBall.mpr
    have h := dist_triangle A A₀ v
    dsimp [d] at hρd ha0
    linarith
  have hBm : B ∈ Metric.closedBall v r := by
    apply Metric.mem_closedBall.mpr
    have h := dist_triangle B B₀ v
    dsimp [d] at hρd hb0
    linarith
  have hCm : C ∈ Metric.closedBall v r := by
    apply Metric.mem_closedBall.mpr
    have h := dist_triangle C C₀ v
    dsimp [d] at hρd hc0
    linarith
  refine ⟨A,B,C,hgood'.1,
    mem_openTriangle_of_positive_dets _ _ _ _ hgood'.1 hgood'.2.1 hgood'.2.2.1 hgood'.2.2.2,
    closedTriangle_subset_closedBall _ _ _ _ _ _ hAm hBm hCm,
    havoid 0 (by omega),havoid 1 (by omega),havoid 2 (by omega),?_ ,?_⟩
  · intro z hz
    refine ⟨hpair 0 1 (by omega) (by omega) z hz,
      hpair 1 2 (by omega) (by omega) z hz,?_⟩
    rw [triangleDet_swap]
    exact neg_ne_zero.mpr (hpair 0 2 (by omega) (by omega) z hz)
  · intro x hx y hy hne
    exact ⟨hforbid 0 (by omega) x hx y hy hne,
      hforbid 1 (by omega) x hx y hy hne,hforbid 2 (by omega) x hx y hy hne⟩

end PSS.Topology

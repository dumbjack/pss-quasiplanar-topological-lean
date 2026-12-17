module

public import PSS.Topology.IndexedGenericity

@[expose] public section
noncomputable section
namespace PSS.Topology

theorem openTriangle_convex (A B C : Point) (hd : triangleDet A B C ≠ 0) :
    Convex ℝ (openTriangle A B C) := by
  rw [convex_iff_segment_subset]
  intro x hx y hy z hz
  rw [← closedSegment_eq_segment] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  rcases eq_or_lt_of_le ht.2 with he | he
  · rw [he,segmentPoint_one]
    exact hy
  · exact segmentPoint_mem_openTriangle A B C x y hd hx
      (openTriangle_subset_closedTriangle A B C hd hy) t ht.1 he

theorem triangle_positive_dets_of_mem (A B C z : Point)
    (hd : 0 < triangleDet A B C) (hz : z ∈ openTriangle A B C) :
    0 < triangleDet A B z ∧ 0 < triangleDet B C z ∧ 0 < triangleDet C A z := by
  have h := triangleDet_chart_coordinates A B C z hd.ne'
  obtain ⟨h1,h2,h3⟩ := (mem_openTriangle_iff_chart A B C z hd.ne').mp hz
  rw [h.1] at h1
  rw [h.2.1] at h2
  have hp : 0 < 1-(triangleChart A B C hd.ne' z).1-(triangleChart A B C hd.ne' z).2 := by linarith
  rw [h.2.2] at hp
  exact ⟨(div_pos_iff_of_pos_right hd).mp h2,(div_pos_iff_of_pos_right hd).mp hp,
    (div_pos_iff_of_pos_right hd).mp h1⟩

/-- Strict containment of finitely many protected points and positive
orientation of a triangle are stable under independent small motions
of all three corners. -/
theorem exists_triangle_perturbation_radius (A B C : Point)
    (hd : 0 < triangleDet A B C) (F : Set Point) (hF : F.Finite)
    (hinside : F ⊆ openTriangle A B C) :
    ∃ ε > 0, ∀ A' B' C' : Point, dist A' A < ε → dist B' B < ε → dist C' C < ε →
      0 < triangleDet A' B' C' ∧ F ⊆ openTriangle A' B' C' := by
  let Q := Point × Point × Point
  let U : Set Q := {p | 0 < triangleDet p.1 p.2.1 p.2.2}
  let W (z : F) : Set Q := {p | 0 < triangleDet p.1 p.2.1 z.val ∧
    0 < triangleDet p.2.1 p.2.2 z.val ∧ 0 < triangleDet p.2.2 p.1 z.val}
  letI : Finite F := hF
  have hU : IsOpen U := by
    apply isOpen_lt (f := fun _ : Q => (0:ℝ)) continuous_const
    unfold triangleDet
    fun_prop
  have hW (z : F) : IsOpen (W z) := by
    have h1 : Continuous (fun p : Q => triangleDet p.1 p.2.1 z.val) := by
      unfold triangleDet; fun_prop
    have h2 : Continuous (fun p : Q => triangleDet p.2.1 p.2.2 z.val) := by
      unfold triangleDet; fun_prop
    have h3 : Continuous (fun p : Q => triangleDet p.2.2 p.1 z.val) := by
      unfold triangleDet; fun_prop
    exact (isOpen_lt (f := fun _ : Q => (0:ℝ)) continuous_const h1).inter
      ((isOpen_lt (f := fun _ : Q => (0:ℝ)) continuous_const h2).inter
        (isOpen_lt (f := fun _ : Q => (0:ℝ)) continuous_const h3))
  have hmem : (A,B,C) ∈ U ∩ ⋂ z : F, W z := by
    refine ⟨hd,Set.mem_iInter.mpr (fun z => ?_)⟩
    exact triangle_positive_dets_of_mem A B C z.val hd (hinside z.property)
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp (hU.inter (isOpen_iInter_of_finite hW)) _ hmem
  refine ⟨ε,hε,?_⟩
  intro A' B' C' ha hb hc
  have h' := hsub (show (A',B',C') ∈ Metric.ball (A,B,C) ε from Metric.mem_ball.mpr
    (show max (dist A' A) (max (dist B' B) (dist C' C)) < ε from max_lt ha (max_lt hb hc)))
  refine ⟨h'.1,?_⟩
  intro z hz
  have hh := Set.mem_iInter.mp h'.2 ⟨z,hz⟩
  exact mem_openTriangle_of_positive_dets _ _ _ _ h'.1 hh.1 hh.2.1 hh.2.2

def squareCorners (R : ℝ) : Set Point :=
  {(-R,-R),(-R,R),(R,-R),(R,R)}

theorem squareCorners_finite (R : ℝ) : (squareCorners R).Finite := by
  unfold squareCorners
  simp

/-- The four corners of the sup-norm ball generate its whole square
by two successive segment interpolations. -/
theorem closedBall_subset_of_squareCorners {S : Set Point} (hS : Convex ℝ S)
    (R : ℝ) (hR : 0 < R) (h : squareCorners R ⊆ S) :
    Metric.closedBall (0:Point) R ⊆ S := by
  intro z hz
  have hb := Metric.mem_closedBall.mp hz
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hb
  change max |z.1-0| |z.2-0| ≤ R at hb
  simp only [sub_zero,max_le_iff,abs_le] at hb
  let t := (z.1+R)/(2*R)
  let u := (z.2+R)/(2*R)
  have ht : t ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (by linarith [hb.1.1]) (by positivity),?_⟩
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [hb.1.2])
  have hu : u ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (by linarith [hb.2.1]) (by positivity),?_⟩
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [hb.2.2])
  have h00 : (-R,-R) ∈ S := h (by simp [squareCorners])
  have h01 : (-R,R) ∈ S := h (by simp [squareCorners])
  have h10 : (R,-R) ∈ S := h (by simp [squareCorners])
  have h11 : (R,R) ∈ S := h (by simp [squareCorners])
  have hseg (x y : Point) (hx : x ∈ S) (hy : y ∈ S) (s : ℝ)
      (hs : s ∈ Set.Icc (0:ℝ) 1) : segmentPoint x y s ∈ S := by
    apply hS.segment_subset hx hy
    rw [← closedSegment_eq_segment]
    exact ⟨s,hs,rfl⟩
  have ha := hseg _ _ h00 h10 t ht
  have hb' := hseg _ _ h01 h11 t ht
  have hc := hseg _ _ ha hb' u hu
  have he : segmentPoint (segmentPoint (-R,-R) (R,-R) t)
      (segmentPoint (-R,R) (R,R) t) u = z := by
    apply Prod.ext <;> dsimp [segmentPoint,t,u] <;> field_simp [hR.ne'] <;> ring
  exact he ▸ hc

/-- Explicit large positively oriented triangle enclosing a prescribed
closed ball strictly. -/
theorem large_triangle_encloses_square (R : ℝ) (hR : 0 < R) :
    0 < triangleDet (-2*R,-2*R) (6*R,-2*R) (-2*R,6*R) ∧
    squareCorners R ⊆ openTriangle (-2*R,-2*R) (6*R,-2*R) (-2*R,6*R) := by
  have hp : 0 < R*R := mul_pos hR hR
  have hd : 0 < triangleDet (-2*R,-2*R) (6*R,-2*R) (-2*R,6*R) := by
    unfold triangleDet
    dsimp
    nlinarith
  refine ⟨hd,?_⟩
  intro z hz
  simp only [squareCorners,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with h | h | h | h <;> subst z <;>
    apply mem_openTriangle_of_positive_dets _ _ _ _ hd <;>
    unfold triangleDet <;> dsimp <;> nlinarith

end PSS.Topology

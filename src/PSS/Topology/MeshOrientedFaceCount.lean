module

public import PSS.Topology.MeshVertexAngleBudgetLite

@[expose] public section
noncomputable section
namespace PSS.Topology

theorem openTriangle_cyclic_of_pos {A B C : Point} (hd : 0 < triangleDet A B C) :
    openTriangle A B C = openTriangle B C A := by
  have hd' : 0 < triangleDet B C A := by rwa [← triangleDet_cyclic A B C]
  ext z
  constructor
  · intro hz
    obtain ⟨h1,h2,h3⟩ := triangle_positive_dets_of_mem A B C z hd hz
    exact mem_openTriangle_of_positive_dets B C A z hd' h2 h3 h1
  · intro hz
    obtain ⟨h1,h2,h3⟩ := triangle_positive_dets_of_mem B C A z hd' hz
    exact mem_openTriangle_of_positive_dets A B C z hd h3 h1 h2

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

theorem EmptyFace.cyclic {M : Set (Set Point)} {i j k : Corner (V := V)}
    (h : T.EmptyFace M i j k) : T.EmptyFace M j k i := by
  refine ⟨by rw [← triangleDet_cyclic (T.corner i) (T.corner j) (T.corner k)]; exact h.1,
    h.2.2.2.1,by rw [closedSegment_symm]; exact h.2.1,
    by rw [closedSegment_symm]; exact h.2.2.1,?_⟩
  rw [← openTriangle_cyclic_of_pos h.1]
  exact h.2.2.2.2

abbrev Triple := Corner (V := V) × Corner (V := V) × Corner (V := V)

def rotate (p : Triple (V := V)) : Triple (V := V) := (p.2.1,p.2.2,p.1)

theorem rotate_three (p : Triple (V := V)) : rotate (rotate (rotate p)) = p := by
  rcases p with ⟨i,j,k⟩; rfl

def orientedFaces (M : Set (Set Point)) : Finset (Triple (V := V)) := by
  classical
  exact Finset.univ.filter (fun p => T.EmptyFace M p.1 p.2.1 p.2.2)

theorem mem_orientedFaces {M : Set (Set Point)} {p : Triple (V := V)} :
    p ∈ T.orientedFaces M ↔ T.EmptyFace M p.1 p.2.1 p.2.2 := by
  classical
  simp [orientedFaces]

theorem rotate_mem_orientedFaces {M : Set (Set Point)} {p : Triple (V := V)}
    (hp : p ∈ T.orientedFaces M) : rotate p ∈ T.orientedFaces M :=
  T.mem_orientedFaces.mpr ((T.mem_orientedFaces.mp hp).cyclic T)

def facePairs (M : Set (Set Point)) (i : Corner (V := V)) :
    Finset (Corner (V := V) × Corner (V := V)) := by
  classical
  exact Finset.univ.filter (fun p => T.EmptyFace M i p.1 p.2)

def tripleAngle (p : Triple (V := V)) : ℝ := T.faceAngle p.1 p.2

theorem sum_rotate_angles (M : Set (Set Point)) :
    ∑ p ∈ T.orientedFaces M, T.tripleAngle (rotate p) =
      ∑ p ∈ T.orientedFaces M, T.tripleAngle p := by
  apply Finset.sum_bij (fun p _ => rotate p)
  · exact fun p hp => T.rotate_mem_orientedFaces hp
  · intro p hp q hq he
    have hh := congrArg (fun p => rotate (rotate p)) he
    simpa only [rotate_three] using hh
  · intro p hp
    exact ⟨rotate (rotate p),T.rotate_mem_orientedFaces (T.rotate_mem_orientedFaces hp),rotate_three p⟩
  · intros; rfl

theorem sum_rotate_twice_angles (M : Set (Set Point)) :
    ∑ p ∈ T.orientedFaces M, T.tripleAngle (rotate (rotate p)) =
      ∑ p ∈ T.orientedFaces M, T.tripleAngle p := by
  calc
    _ = ∑ p ∈ T.orientedFaces M, T.tripleAngle (rotate p) := by
      apply Finset.sum_bij (fun p _ => rotate p)
      · exact fun p hp => T.rotate_mem_orientedFaces hp
      · intro p hp q hq he
        have hh := congrArg (fun p => rotate (rotate p)) he
        simpa only [rotate_three] using hh
      · intro p hp
        exact ⟨rotate (rotate p),T.rotate_mem_orientedFaces (T.rotate_mem_orientedFaces hp),rotate_three p⟩
      · intros; rfl
    _ = _ := T.sum_rotate_angles M

theorem orientedFace_angle_sum (M : Set (Set Point)) :
    3*(∑ p ∈ T.orientedFaces M, T.tripleAngle p) =
      (T.orientedFaces M).card * Real.pi := by
  have hsum : ∑ p ∈ T.orientedFaces M, (T.tripleAngle p + T.tripleAngle (rotate p) +
      T.tripleAngle (rotate (rotate p))) =
      ∑ _p ∈ T.orientedFaces M, Real.pi := by
    apply Finset.sum_congr rfl
    intro p hp
    exact meshAngle_triangle_sum (T.mem_orientedFaces.mp hp).1
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,T.sum_rotate_angles M,
    T.sum_rotate_twice_angles M,Finset.sum_const,nsmul_eq_mul] at hsum
  linarith

theorem total_face_angle_budget (M : Set (Set Point)) :
    ∑ p ∈ T.orientedFaces M, T.tripleAngle p ≤
      (Fintype.card (Corner (V := V)):ℝ)*(2*Real.pi) := by
  classical
  have hsplit : ∑ p ∈ T.orientedFaces M, T.tripleAngle p =
      ∑ i : Corner (V := V), ∑ p ∈ T.facePairs M i, T.faceAngle i p := by
    unfold orientedFaces facePairs
    simp only [Finset.sum_filter]
    rw [← Finset.univ_product_univ,Finset.sum_product]
    rfl
  rw [hsplit]
  calc
    _ ≤ ∑ _i : Corner (V := V), 2*Real.pi :=
      Finset.sum_le_sum (fun i _ => T.empty_face_angle_budget M i (T.facePairs M i)
        (by intro p hp; exact (Finset.mem_filter.mp hp).2))
    _ = _ := by simp [nsmul_eq_mul]

/-- The total number of oriented empty triangular cycles is at most
six times the number of corners; each unoriented face occurs three
times. This supplies a linear resource bound without Euler. -/
theorem orientedFaces_card_le (M : Set (Set Point)) :
    (T.orientedFaces M).card ≤ 6*Fintype.card (Corner (V := V)) := by
  have hs := T.orientedFace_angle_sum M
  have hb := T.total_face_angle_budget M
  have h : ((T.orientedFaces M).card:ℝ)*Real.pi ≤
      (6*(Fintype.card (Corner (V := V)):ℝ))*Real.pi := by nlinarith
  exact_mod_cast (le_of_mul_le_mul_right h Real.pi_pos)

end GenericTriangleSystem
end PSS.Topology

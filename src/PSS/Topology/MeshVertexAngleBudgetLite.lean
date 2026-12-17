module

public import PSS.Topology.MeshAngleIntervalsLite

@[expose] public section
noncomputable section
namespace PSS.Topology
variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

def EmptyFace (M : Set (Set Point)) (i j k : Corner (V := V)) : Prop :=
  0 < triangleDet (T.corner i) (T.corner j) (T.corner k) ∧
  closedSegment (T.corner i) (T.corner j) ∈ M ∧
  closedSegment (T.corner i) (T.corner k) ∈ M ∧
  closedSegment (T.corner j) (T.corner k) ∈ M ∧
  ∀ s ∈ M, Disjoint s (openTriangle (T.corner i) (T.corner j) (T.corner k))

theorem EmptyFace.indices_ne {M : Set (Set Point)} {i j k : Corner (V := V)}
    (h : T.EmptyFace M i j k) : i ≠ j ∧ j ≠ k ∧ i ≠ k := by
  have hd := h.1
  refine ⟨?_,?_,?_⟩ <;> intro he <;> subst_vars <;> simp [triangleDet] at hd <;> nlinarith

def faceAngle (i : Corner (V := V)) (p : Corner (V := V) × Corner (V := V)) : ℝ :=
  meshAngle (T.corner i) (T.corner p.1) (T.corner p.2)

def angleStart (i : Corner (V := V)) (p : Corner (V := V) × Corner (V := V) × Fin 2) : ℝ :=
  meshDirection (T.corner i) (T.corner p.1) - if p.2.2 = 0 then 0 else 2*Real.pi

theorem angleStart_coe (i : Corner (V := V)) (p : Corner (V := V) × Corner (V := V) × Fin 2) :
    (T.angleStart i p : Real.Angle) = (meshDirection (T.corner i) (T.corner p.1) : Real.Angle) := by
  by_cases h : p.2.2 = 0
  · simp [angleStart,h]
  · simpa [angleStart,h] using meshDirection_coe_sub_period (T.corner i) (T.corner p.1)

def clippedSector (i : Corner (V := V)) (p : Corner (V := V) × Corner (V := V) × Fin 2) : Set ℝ :=
  Set.Ioo (T.angleStart i p) (T.angleStart i p+T.faceAngle i (p.1,p.2.1)) ∩ Set.Ioo (-Real.pi) Real.pi

theorem EmptyFace.angleStart_injective {M : Set (Set Point)} {i : Corner (V := V)}
    {p q : Corner (V := V) × Corner (V := V) × Fin 2}
    (hp : T.EmptyFace M i p.1 p.2.1) (hq : T.EmptyFace M i q.1 q.2.1)
    (he : T.angleStart i p = T.angleStart i q) : p=q := by
  have hpne := hp.indices_ne T
  have hqne := hq.indices_ne T
  have hj : p.1 = q.1 := by
    by_contra hn
    have hAngle := meshAngle_eq_of_lift_difference
      (fun h => hpne.1 (T.corner_injective h))
      (fun h => hqne.1 (T.corner_injective h))
      (T.angleStart i p) (T.angleStart i q)
      (T.angleStart_coe i p) (T.angleStart_coe i q)
      (by rw [he,sub_self]; exact ⟨by linarith [Real.pi_pos],Real.pi_pos.le⟩)
    rw [he,sub_self] at hAngle
    have hzero := (Complex.arg_eq_zero_iff.mp hAngle).2
    rw [meshVec_ratio_im] at hzero
    exact (T.triples_generic i p.1 q.1 hpne.1 hn hqne.1)
      ((div_eq_zero_iff.mp hzero).resolve_right (Complex.normSq_pos.mpr (meshVec_ne_zero
        (fun h => hpne.1 (T.corner_injective h)))).ne')
  have hk : p.2.1 = q.2.1 := by
    have hq' : T.EmptyFace M i p.1 q.2.1 := by rwa [hj]
    exact T.left_empty_triangle_unique M i p.1 p.2.1 q.2.1 hpne.1 hpne.2.2 hqne.2.2
      hp.1 hq'.1 hp.2.2.1 hq'.2.2.1 hp.2.2.2.2 hq'.2.2.2.2
  have hs : p.2.2 = q.2.2 := by
    unfold angleStart at he
    rw [hj] at he
    rcases p with ⟨a,b,c⟩
    rcases q with ⟨d,e,f⟩
    simp only at *
    fin_cases c <;> fin_cases f <;> simp at he ⊢ <;> linarith [Real.pi_pos]
  exact Prod.ext hj (Prod.ext hk hs)

theorem EmptyFace.clippedSector_disjoint {M : Set (Set Point)} {i : Corner (V := V)}
    {p q : Corner (V := V) × Corner (V := V) × Fin 2}
    (hp : T.EmptyFace M i p.1 p.2.1) (hq : T.EmptyFace M i q.1 q.2.1) (hne : p ≠ q) :
    Disjoint (T.clippedSector i p) (T.clippedSector i q) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have he := fun h => hne (hp.angleStart_injective T hq h)
  have hpne := hp.indices_ne T
  have hqne := hq.indices_ne T
  rcases lt_or_gt_of_ne he with h | h
  · have hm : T.angleStart i q ∈ Set.Ioo (T.angleStart i p)
        (T.angleStart i p+T.faceAngle i (p.1,p.2.1)) := ⟨h,hy.1.1.trans hx.1.2⟩
    obtain ⟨z,hz,ho⟩ := direction_lift_no_selected_ray hp.1
      (fun h => hqne.1 (T.corner_injective h)) _ _ (T.angleStart_coe i p) (T.angleStart_coe i q) hm
    exact (Set.disjoint_left.mp (hp.2.2.2.2 _ hq.2.1)) hz ho
  · have hm : T.angleStart i p ∈ Set.Ioo (T.angleStart i q)
        (T.angleStart i q+T.faceAngle i (q.1,q.2.1)) := ⟨h,hx.1.1.trans hy.1.2⟩
    obtain ⟨z,hz,ho⟩ := direction_lift_no_selected_ray hq.1
      (fun h => hpne.1 (T.corner_injective h)) _ _ (T.angleStart_coe i q) (T.angleStart_coe i p) hm
    exact (Set.disjoint_left.mp (hq.2.2.2.2 _ hp.2.1)) hz ho

/-- Actual empty triangular cycles at any fixed corner have total
angle at most one revolution. No planar Euler theorem is assumed. -/
theorem empty_face_angle_budget (M : Set (Set Point)) (i : Corner (V := V))
    (S : Finset (Corner (V := V) × Corner (V := V)))
    (hS : ∀ p ∈ S, T.EmptyFace M i p.1 p.2) :
    ∑ p ∈ S, T.faceAngle i p ≤ 2*Real.pi := by
  classical
  let W := S ×ˢ (Finset.univ : Finset (Fin 2))
  let f : (Corner (V := V) × Corner (V := V)) × Fin 2 → Set ℝ :=
    fun p => T.clippedSector i (p.1.1,p.1.2,p.2)
  have hdis : (↑W : Set ((Corner (V := V) × Corner (V := V)) × Fin 2)).PairwiseDisjoint f := by
    intro p hp q hq hne
    have hp' := (Finset.mem_product.mp hp).1
    have hq' := (Finset.mem_product.mp hq).1
    exact (hS _ hp').clippedSector_disjoint T (hS _ hq') (fun he => hne
      (Prod.ext (Prod.ext (congrArg (fun r : Corner (V := V) × Corner (V := V) × Fin 2 => r.1) he) (congrArg (fun r => r.2.1) he))
        (congrArg (fun r => r.2.2) he)))
  let start := fun p : (Corner (V := V) × Corner (V := V)) × Fin 2 =>
    T.angleStart i (p.1.1,p.1.2,p.2)
  let angle := fun p : (Corner (V := V) × Corner (V := V)) × Fin 2 => T.faceAngle i p.1
  let a := fun p => clippedLo (start p)
  let b := fun p => clippedHi (start p) (angle p)
  have heq (p : (Corner (V := V) × Corner (V := V)) × Fin 2) :
      f p = Set.Ioo (a p) (b p) := clipped_interval_eq _ _
  have hbounds (p : (Corner (V := V) × Corner (V := V)) × Fin 2) (hp : p ∈ W) :
      -Real.pi ≤ a p ∧ a p ≤ b p ∧ b p ≤ Real.pi := by
    apply clipped_endpoints_bounds
    have h := (meshDirection_range (T.corner i) (T.corner p.1.1)).2
    dsimp [start,angleStart]
    split <;> linarith [Real.pi_pos]
  have hdis' : (↑W : Set ((Corner (V := V) × Corner (V := V)) × Fin 2)).PairwiseDisjoint
      (fun p => Set.Ioo (a p) (b p)) := by
    intro p hp q hq hn
    change Disjoint (Set.Ioo (a p) (b p)) (Set.Ioo (a q) (b q))
    rw [← heq p,← heq q]
    exact hdis hp hq hn
  have hlen := finite_disjoint_interval_length_le W a b (-Real.pi) Real.pi
    (by linarith [Real.pi_pos]) hbounds hdis'
  have hsum : ∑ p ∈ W, (b p-a p) = ∑ p ∈ S, T.faceAngle i p := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Fin.sum_univ_two]
    have hd := (hS p hp).1
    simpa [a,b,start,angle,angleStart,sub_zero] using
      clipped_angular_length_real (meshDirection (T.corner i) (T.corner p.1))
        (T.faceAngle i p) (meshDirection_range _ _) (meshAngle_pos_lt_pi hd)
  rw [hsum] at hlen
  linarith

end GenericTriangleSystem
end PSS.Topology

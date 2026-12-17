module

public import PSS.Topology.MeshAngleSum
public import PSS.Topology.FiniteIntervalLength

@[expose] public section

noncomputable section
namespace PSS.Topology

def meshDirection (A B : Point) : ℝ := (meshVec A B).arg

theorem meshDirection_range (A B : Point) :
    meshDirection A B ∈ Set.Ioc (-Real.pi) Real.pi :=
  Complex.arg_mem_Ioc _

theorem meshAngle_coe_direction {A B C : Point} (hAB : A ≠ B) (hAC : A ≠ C) :
    (meshAngle A B C : Real.Angle) =
      (meshDirection A C : Real.Angle)-(meshDirection A B : Real.Angle) :=
  Complex.arg_div_coe_angle (meshVec_ne_zero hAC) (meshVec_ne_zero hAB)

theorem meshAngle_eq_of_lift_difference {A B C : Point} (hAB : A ≠ B) (hAC : A ≠ C)
    (u v : ℝ) (hu : (u : Real.Angle) = (meshDirection A B : Real.Angle))
    (hv : (v : Real.Angle) = (meshDirection A C : Real.Angle))
    (hrange : v-u ∈ Set.Ioc (-Real.pi) Real.pi) :
    meshAngle A B C = v-u := by
  have h := meshAngle_coe_direction hAB hAC
  rw [← hu,← hv,← Real.Angle.coe_sub] at h
  have hh := congrArg Real.Angle.toReal h
  change ((meshAngle A B C : ℝ) : Real.Angle).toReal = ((v-u : ℝ) : Real.Angle).toReal at hh
  have hm : meshAngle A B C ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
  rw [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hm,
    Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hrange] at hh
  exact hh

theorem meshAngle_pos_implies_det_pos {A B C : Point} (h : 0 < meshAngle A B C)
    (hlt : meshAngle A B C < Real.pi) : 0 < triangleDet A B C := by
  have hnon := Complex.arg_nonneg_iff.mp h.le
  have hne : (meshVec A C / meshVec A B).im ≠ 0 := by
    intro he
    by_cases hr : 0 ≤ (meshVec A C / meshVec A B).re
    · exact h.ne' (Complex.arg_eq_zero_iff.mpr ⟨hr,he⟩)
    · exact hlt.ne (Complex.arg_eq_pi_iff.mpr ⟨lt_of_not_ge hr,he⟩)
  have hp := lt_of_le_of_ne hnon hne.symm
  rw [meshVec_ratio_im] at hp
  by_contra! hn
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn (Complex.normSq_nonneg _))) hp

theorem meshAngle_neg_implies_det_neg {A B C : Point} (h : meshAngle A B C < 0) :
    triangleDet A B C < 0 := by
  have hn := Complex.arg_neg_iff.mp h
  rw [meshVec_ratio_im] at hn
  by_contra! hp
  exact (not_lt_of_ge (div_nonneg hp (Complex.normSq_nonneg _))) hn

theorem direction_lift_no_selected_ray {A B C Q : Point}
    (hd : 0 < triangleDet A B C) (hAQ : A ≠ Q)
    (u v : ℝ) (hu : (u : Real.Angle) = (meshDirection A B : Real.Angle))
    (hv : (v : Real.Angle) = (meshDirection A Q : Real.Angle))
    (hint : v ∈ Set.Ioo u (u+meshAngle A B C)) :
    ∃ z ∈ closedSegment A Q, z ∈ openTriangle A B C := by
  have hAB : A ≠ B := by
    intro he; subst_vars; simp [triangleDet] at hd
  have hAC : A ≠ C := by
    intro he; subst_vars; simp [triangleDet] at hd
  have hθ := meshAngle_pos_lt_pi hd
  have hw : ((u+meshAngle A B C : ℝ) : Real.Angle) = (meshDirection A C : Real.Angle) := by
    rw [Real.Angle.coe_add,hu,meshAngle_coe_direction hAB hAC]
    abel
  have h1 := meshAngle_eq_of_lift_difference hAB hAQ u v hu hv
    ⟨by linarith [hint.1,Real.pi_pos],by linarith [hint.2,hθ.2]⟩
  have h2 := meshAngle_eq_of_lift_difference hAC hAQ (u+meshAngle A B C) v hw hv
    ⟨by linarith [hint.1,hθ.2],by linarith [hint.2,Real.pi_pos]⟩
  exact segment_enters_wedge_of_det hd
    (meshAngle_pos_implies_det_pos (by linarith [h1,hint.1]) (by linarith [h1,hint.2,hθ.2]))
    (meshAngle_neg_implies_det_neg (by linarith [h2,hint.2]))

theorem meshDirection_coe_sub_period (A B : Point) :
    ((meshDirection A B-2*Real.pi : ℝ) : Real.Angle) = (meshDirection A B : Real.Angle) := by
  rw [Real.Angle.coe_sub]
  have h : ((2*Real.pi : ℝ) : Real.Angle) = 0 :=
    Real.Angle.coe_eq_zero_iff.mpr ⟨1,by simp⟩
  rw [h,sub_zero]

/-- Lower endpoint of an angular interval clipped to a period. -/
def clippedLo (u : ℝ) : ℝ := max u (-Real.pi)

/-- An empty clipped interval is represented by two equal endpoints. -/
def clippedHi (u a : ℝ) : ℝ := max (clippedLo u) (min (u+a) Real.pi)

theorem clipped_interval_eq (u a : ℝ) :
    Set.Ioo u (u+a) ∩ Set.Ioo (-Real.pi) Real.pi =
      Set.Ioo (clippedLo u) (clippedHi u a) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    exact ⟨max_lt h1 h3,(lt_min h2 h4).trans_le (le_max_right _ _)⟩
  · rintro ⟨hl,hr⟩
    have hm : x < min (u+a) Real.pi :=
      (lt_max_iff.mp hr).resolve_left (not_lt_of_ge hl.le)
    exact ⟨⟨(le_max_left _ _).trans_lt hl,hm.trans_le (min_le_left _ _)⟩,
      (le_max_right _ _).trans_lt hl,hm.trans_le (min_le_right _ _)⟩

theorem clipped_endpoints_bounds (u a : ℝ) (hu : u ≤ Real.pi) :
    -Real.pi ≤ clippedLo u ∧ clippedLo u ≤ clippedHi u a ∧ clippedHi u a ≤ Real.pi := by
  exact ⟨le_max_right _ _,le_max_left _ _,
    max_le (max_le hu (by linarith [Real.pi_pos])) (min_le_right _ _)⟩

/-- The two lifted pieces have exactly the original real angle length. -/
theorem clipped_angular_length_real (u a : ℝ) (hu : u ∈ Set.Ioc (-Real.pi) Real.pi)
    (ha : 0 < a ∧ a < Real.pi) :
    (clippedHi u a-clippedLo u) +
      (clippedHi (u-2*Real.pi) a-clippedLo (u-2*Real.pi)) = a := by
  have hl : clippedLo u = u := max_eq_left hu.1.le
  have hl' : clippedLo (u-2*Real.pi) = -Real.pi := max_eq_right (by linarith [hu.2])
  have hmin : min (u-2*Real.pi+a) Real.pi = u-2*Real.pi+a :=
    min_eq_left (by linarith [hu.2,ha.2,Real.pi_pos])
  unfold clippedHi
  rw [hl,hl',hmin,max_eq_right (le_min (by linarith [ha.1]) hu.2)]
  by_cases h : u+a ≤ Real.pi
  · rw [min_eq_left h,max_eq_left (by linarith)]
    ring
  · have h' := le_of_not_ge h
    rw [min_eq_right h',max_eq_right (by linarith)]
    ring

end PSS.Topology

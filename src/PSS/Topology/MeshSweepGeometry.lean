module

public import PSS.Topology.MeshFirstRayHit

@[expose] public section

noncomputable section
namespace PSS.Topology

theorem triangleChart_det_origin (A X C P Q : Point)
    (hd : triangleDet A X C ≠ 0) :
    triangleDet A P Q =
      triangleDet A X C *
        ((triangleChart A X C hd P).1*(triangleChart A X C hd Q).2 -
         (triangleChart A X C hd P).2*(triangleChart A X C hd Q).1) := by
  change triangleDet A P Q = triangleDet A X C *
    ((triangleCoordinates A X C P).1*(triangleCoordinates A X C Q).2 -
     (triangleCoordinates A X C P).2*(triangleCoordinates A X C Q).1)
  simp only [triangleCoordinates]
  field_simp [hd]
  unfold triangleDet
  ring

def wedgeScore (A X C Q : Point) (hd : triangleDet A X C ≠ 0) (p : Point) : ℝ :=
  (triangleChart A X C hd Q).2*(triangleChart A X C hd p).1 -
  (triangleChart A X C hd Q).1*(triangleChart A X C hd p).2

theorem wedgeScore_affine (A X C Q P R : Point) (hd : triangleDet A X C ≠ 0) (t : ℝ) :
    wedgeScore A X C Q hd (segmentPoint P R t) =
      (1-t)*wedgeScore A X C Q hd P+t*wedgeScore A X C Q hd R := by
  unfold wedgeScore
  rw [triangleChart_segmentPoint]
  simp only [segmentPoint]
  ring

theorem wedgeScore_A (A X C Q : Point) (hd : triangleDet A X C ≠ 0) :
    wedgeScore A X C Q hd A = 0 := by
  simp [wedgeScore]

theorem wedgeScore_Q (A X C Q : Point) (hd : triangleDet A X C ≠ 0) :
    wedgeScore A X C Q hd Q = 0 := by
  unfold wedgeScore
  ring

theorem wedgeScore_zero_on_ray {A X C Q z : Point} (hd : triangleDet A X C ≠ 0)
    (hz : z ∈ closedSegment A Q) :
    wedgeScore A X C Q hd z = 0 := by
  obtain ⟨t,ht,rfl⟩ := hz
  rw [wedgeScore_affine,wedgeScore_A,wedgeScore_Q]
  ring

theorem wedgeScore_nonpos_on_far_ray {A X C Q z : Point} (hd : triangleDet A X C ≠ 0)
    (hQ : Q ∈ closedTriangle A X C hd) (hz : z ∈ closedSegment C A) :
    wedgeScore A X C Q hd z ≤ 0 := by
  obtain ⟨t,ht,rfl⟩ := hz
  have hC : wedgeScore A X C Q hd C ≤ 0 := by
    unfold wedgeScore
    rw [triangleChart_C]
    have h := hQ.1
    change 0 ≤ (triangleChart A X C hd Q).1 at h
    simp
    exact h
  rw [wedgeScore_affine,wedgeScore_A,mul_zero,add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hC

theorem wedgeScore_positive_enters {A X C Q U z : Point} (hd : triangleDet A X C ≠ 0)
    (hQ : Q ∈ closedTriangle A X C hd) (hqY : 0 < (triangleChart A X C hd Q).2)
    (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) (hz : z = segmentPoint A Q t)
    (hU : 0 < wedgeScore A X C Q hd U) :
    ∃ w ∈ closedSegment z U, w ∈ openTriangle A X C ∧
      0 < wedgeScore A X C Q hd w := by
  let φ := triangleChart A X C hd
  let f := fun s : ℝ => φ (segmentPoint z U s)
  let E : Set ℝ := {s | 0 < (f s).2 ∧ (f s).1+(f s).2 < 1}
  have hf : Continuous f := φ.continuous.comp (by unfold segmentPoint; fun_prop)
  have hE : IsOpen E :=
    (isOpen_lt (f := fun _ : ℝ => (0:ℝ)) continuous_const hf.snd).inter
      (isOpen_lt (g := fun _ : ℝ => (1:ℝ)) (hf.fst.add hf.snd) continuous_const)
  have hzφ : φ z = (t*(φ Q).1,t*(φ Q).2) := by
    rw [hz]
    change triangleChart A X C hd (segmentPoint A Q t) = _
    rw [triangleChart_segmentPoint,triangleChart_A]
    simp [segmentPoint,φ]
  have hzY : 0 < (φ z).2 := by rw [hzφ]; exact mul_pos ht.1 hqY
  have hzH : (φ z).1+(φ z).2 < 1 := by
    rw [hzφ]
    have h := mul_le_mul_of_nonneg_left hQ.2.2 ht.1.le
    change t*((φ Q).1+(φ Q).2) ≤ t*1 at h
    linarith [ht.2,mul_add t (φ Q).1 (φ Q).2]
  have h0 : (0:ℝ) ∈ E := by
    change 0 < (φ (segmentPoint z U 0)).2 ∧
      (φ (segmentPoint z U 0)).1+(φ (segmentPoint z U 0)).2 < 1
    rw [segmentPoint_zero]
    exact ⟨hzY,hzH⟩
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hE 0 h0
  let s := min ε 1/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsε : s < ε := by
    have h := min_le_left ε (1:ℝ)
    dsimp [s] at hs ⊢
    linarith
  have hs1 : s < 1 := by
    have h := min_le_right ε (1:ℝ)
    dsimp [s] at hs ⊢
    linarith
  have hsE := hsub (show s ∈ Metric.ball (0:ℝ) ε from by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs]
    exact hsε)
  let w := segmentPoint z U s
  have hwy : 0 < (φ w).2 := hsE.1
  have hwH : (φ w).1+(φ w).2 < 1 := hsE.2
  have hzs : wedgeScore A X C Q hd z = 0 :=
    wedgeScore_zero_on_ray hd ⟨t,Set.Ioo_subset_Icc_self ht,hz.symm⟩
  have hws : 0 < wedgeScore A X C Q hd w := by
    change 0 < wedgeScore A X C Q hd (segmentPoint z U s)
    rw [wedgeScore_affine,hzs,mul_zero,zero_add]
    exact mul_pos hs hU
  have hwx : 0 < (φ w).1 := by
    by_contra! hn
    have h1 := mul_nonpos_of_nonneg_of_nonpos hqY.le hn
    have h2 := mul_nonneg hQ.1 hwy.le
    change 0 < (φ Q).2*(φ w).1-(φ Q).1*(φ w).2 at hws
    linarith
  exact ⟨w,⟨s,⟨hs.le,hs1.le⟩,rfl⟩,(mem_openTriangle_iff_chart A X C _ hd).mpr ⟨hwx,hwy,hwH⟩,hws⟩

theorem chart_other_endpoint_height {A X C U : Point}
    (hd : triangleDet A X C ≠ 0) (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hX : X = segmentPoint C U s) :
    (triangleChart A X C hd U).2 < 0 ∧ triangleHeight A X C hd U = 1 := by
  let φ := triangleChart A X C hd
  have he : φ X = φ (segmentPoint C U s) := congrArg φ hX
  change triangleChart A X C hd X = _ at he
  rw [triangleChart_segmentPoint,triangleChart_B,triangleChart_C] at he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change (1:ℝ) = (1-s)*0+s*(φ U).1 at hx
  change (0:ℝ) = (1-s)*1+s*(φ U).2 at hy
  have hneg : (φ U).2 < 0 := by
    by_contra! hn
    have h := mul_nonneg hs.1.le hn
    linarith [hs.2]
  refine ⟨hneg,?_⟩
  change (φ U).1+(φ U).2 = 1
  have he' : s*((φ U).1+(φ U).2-1) = 0 := by linarith [mul_add s (φ U).1 (φ U).2]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hs.1.ne'))

theorem chart_height_constant_on_segment {A X C U z : Point}
    (hd : triangleDet A X C ≠ 0) (hU : triangleHeight A X C hd U = 1)
    (hz : z ∈ closedSegment C U) :
    triangleHeight A X C hd z = 1 := by
  obtain ⟨s,hs,rfl⟩ := hz
  rw [triangleHeight_affine,hU,show triangleHeight A X C hd C = 1 by simp [triangleHeight]]
  ring

end PSS.Topology

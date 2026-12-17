module

public import PSS.Topology.MeshFaceCoverage

@[expose] public section

noncomputable section
namespace PSS.Topology

def meshVec (A B : Point) : ℂ := (B.1-A.1:ℝ) + (B.2-A.2:ℝ)*Complex.I

theorem meshVec_re (A B : Point) : (meshVec A B).re = B.1-A.1 := by
  simp [meshVec,Complex.mul_re]

theorem meshVec_im (A B : Point) : (meshVec A B).im = B.2-A.2 := by
  simp [meshVec,Complex.mul_im]

theorem meshVec_ne_zero {A B : Point} (h : A ≠ B) : meshVec A B ≠ 0 := by
  intro he
  apply h
  have hx := congrArg Complex.re he
  have hy := congrArg Complex.im he
  rw [meshVec_re,Complex.zero_re] at hx
  rw [meshVec_im,Complex.zero_im] at hy
  exact Prod.ext (by linarith) (by linarith)

theorem meshVec_rev (A B : Point) : meshVec B A = -meshVec A B := by
  apply Complex.ext <;> simp [meshVec_re,meshVec_im] <;> ring

theorem meshVec_ratio_im (A B C : Point) :
    (meshVec A C / meshVec A B).im = triangleDet A B C / Complex.normSq (meshVec A B) := by
  rw [Complex.div_im,meshVec_re,meshVec_re,meshVec_im,meshVec_im,← sub_div]
  unfold triangleDet
  ring

def meshAngle (A B C : Point) : ℝ := (meshVec A C / meshVec A B).arg

theorem meshAngle_pos_lt_pi {A B C : Point} (hd : 0 < triangleDet A B C) :
    0 < meshAngle A B C ∧ meshAngle A B C < Real.pi := by
  have hab : A ≠ B := by
    intro h
    subst_vars
    simp [triangleDet] at hd
  have hi : 0 < (meshVec A C / meshVec A B).im := by
    rw [meshVec_ratio_im]
    exact div_pos hd (Complex.normSq_pos.mpr (meshVec_ne_zero hab))
  have hn := Complex.arg_nonneg_iff.mpr hi.le
  refine ⟨lt_of_le_of_ne hn (fun he => hi.ne' (Complex.arg_eq_zero_iff.mp he.symm).2),
    Complex.arg_lt_pi_iff.mpr (Or.inr hi.ne')⟩

theorem meshAngle_triangle_sum {A B C : Point} (hd : 0 < triangleDet A B C) :
    meshAngle A B C + meshAngle B C A + meshAngle C A B = Real.pi := by
  have hab : A ≠ B := by
    intro h
    subst_vars
    simp [triangleDet] at hd
  have hbc : B ≠ C := by
    intro h
    rw [h,triangleDet_self_right] at hd
    exact (lt_irrefl _) hd
  have hca : C ≠ A := by
    intro h
    subst_vars
    simp [triangleDet] at hd
  let x := meshVec A C / meshVec A B
  let y := meshVec B A / meshVec B C
  let z := meshVec C B / meshVec C A
  have hx : x ≠ 0 := div_ne_zero (meshVec_ne_zero hca.symm) (meshVec_ne_zero hab)
  have hy : y ≠ 0 := div_ne_zero (meshVec_ne_zero hab.symm) (meshVec_ne_zero hbc)
  have hz : z ≠ 0 := div_ne_zero (meshVec_ne_zero hbc.symm) (meshVec_ne_zero hca)
  have hprod : x*y*z = -1 := by
    dsimp [x,y,z]
    rw [meshVec_rev A B,meshVec_rev B C,meshVec_rev A C]
    field_simp [meshVec_ne_zero hab,meshVec_ne_zero hbc,meshVec_ne_zero hca.symm]
    <;> ring
  have hcoe : ((meshAngle A B C+meshAngle B C A+meshAngle C A B : ℝ) : Real.Angle) = (Real.pi : Real.Angle) := by
    change ((x.arg+y.arg+z.arg : ℝ) : Real.Angle) = _
    rw [Real.Angle.coe_add,Real.Angle.coe_add,← Complex.arg_mul_coe_angle hx hy,
      ← Complex.arg_mul_coe_angle (mul_ne_zero hx hy) hz,hprod,Complex.arg_neg_one]
  have hzero : ((meshAngle A B C+meshAngle B C A+meshAngle C A B-Real.pi : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub,hcoe,sub_self]
  obtain ⟨n,hn⟩ := Real.Angle.coe_eq_zero_iff.mp hzero
  rw [zsmul_eq_mul] at hn
  have h1 := meshAngle_pos_lt_pi hd
  have hd2 : 0 < triangleDet B C A := by rwa [← triangleDet_cyclic A B C]
  have hd3 : 0 < triangleDet C A B := by rwa [← triangleDet_cyclic B C A]
  have h2 := meshAngle_pos_lt_pi hd2
  have h3 := meshAngle_pos_lt_pi hd3
  have hnlo : -1 < n := by
    by_contra! h
    have h' : (n:ℝ) ≤ -1 := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ 2*Real.pi by positivity),Real.pi_pos]
  have hnhi : n < 1 := by
    by_contra! h
    have h' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ 2*Real.pi by positivity)]
  have hn0 : n = 0 := by omega
  simp [hn0] at hn
  linarith

end PSS.Topology

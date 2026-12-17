module

public import PSS.Topology.ActualSideEventTransport
public import PSS.Topology.HalfplaneCrosscut
public import PSS.Topology.TriangleRayExit

@[expose] public section
set_option maxHeartbeats 600000


noncomputable section
namespace PSS.Topology


open unitInterval


/-- A two-coordinate chart of a triangle into the closed upper half-plane.
The two sides issuing from the first vertex are sent to the two rays of the real axis,
while the open triangle is sent to the open upper half-plane. -/
def triangleWedgeMap (A B C : Point) (hd : triangleDet A B C ≠ 0) (z : Point) : ℂ :=
  let q := triangleChart A B C hd z
  ((q.1 - q.2 : ℝ) : ℂ) + ((q.1 * q.2 : ℝ) : ℂ) * Complex.I


theorem triangleWedgeMap_continuous (A B C : Point) (hd : triangleDet A B C ≠ 0) :
    Continuous (triangleWedgeMap A B C hd) := by
  unfold triangleWedgeMap
  fun_prop


theorem triangleChart_sideAC (A B C : Point) (hd : triangleDet A B C ≠ 0)
    {z : Point} (hz : z ∈ closedSegment A C) :
    (triangleChart A B C hd z).1 = 0 ∧
      0 ≤ (triangleChart A B C hd z).2 ∧ (triangleChart A B C hd z).2 ≤ 1 := by
  rcases hz with ⟨t, ht, rfl⟩
  rw [triangleChart_segmentPoint, triangleChart_A, triangleChart_C]
  simp [segmentPoint]
  exact ht


theorem triangleChart_sideAB (A B C : Point) (hd : triangleDet A B C ≠ 0)
    {z : Point} (hz : z ∈ closedSegment A B) :
    (triangleChart A B C hd z).2 = 0 ∧
      0 ≤ (triangleChart A B C hd z).1 ∧ (triangleChart A B C hd z).1 ≤ 1 := by
  rcases hz with ⟨t, ht, rfl⟩
  rw [triangleChart_segmentPoint, triangleChart_A, triangleChart_B]
  simp [segmentPoint]
  exact ht


theorem triangleChart_sideAC_strict (A B C : Point) (hd : triangleDet A B C ≠ 0)
    {z : Point} (hz : z ∈ closedSegment A C) (hA : z ≠ A) (hC : z ≠ C) :
    0 < (triangleChart A B C hd z).2 ∧ (triangleChart A B C hd z).2 < 1 := by
  rcases hz with ⟨t, ht, rfl⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    intro h
    apply hA
    subst t
    simp [segmentPoint])
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
    intro h
    apply hC
    subst t
    simp [segmentPoint])
  rw [triangleChart_segmentPoint, triangleChart_A, triangleChart_C]
  simpa [segmentPoint] using And.intro ht0 ht1


theorem triangleChart_sideAB_strict (A B C : Point) (hd : triangleDet A B C ≠ 0)
    {z : Point} (hz : z ∈ closedSegment A B) (hA : z ≠ A) (hB : z ≠ B) :
    0 < (triangleChart A B C hd z).1 ∧ (triangleChart A B C hd z).1 < 1 := by
  rcases hz with ⟨t, ht, rfl⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    intro h
    apply hA
    subst t
    simp [segmentPoint])
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
    intro h
    apply hB
    subst t
    simp [segmentPoint])
  rw [triangleChart_segmentPoint, triangleChart_A, triangleChart_B]
  simpa [segmentPoint] using And.intro ht0 ht1


theorem triangleWedgeMap_injective (A B C : Point) (hd : triangleDet A B C ≠ 0)
    {x y : Point}
    (hx₁ : 0 ≤ (triangleChart A B C hd x).1)
    (hx₂ : 0 ≤ (triangleChart A B C hd x).2)
    (hy₁ : 0 ≤ (triangleChart A B C hd y).1)
    (hy₂ : 0 ≤ (triangleChart A B C hd y).2)
    (hxy : triangleWedgeMap A B C hd x = triangleWedgeMap A B C hd y) : x = y := by
  apply (triangleChart A B C hd).injective
  have hre := congrArg Complex.re hxy
  have him := congrArg Complex.im hxy
  simp [triangleWedgeMap] at hre him
  have hsumSq :
      ((triangleChart A B C hd x).1 + (triangleChart A B C hd x).2)^2 =
      ((triangleChart A B C hd y).1 + (triangleChart A B C hd y).2)^2 := by
    nlinarith [hre, him]
  have hsum :
      (triangleChart A B C hd x).1 + (triangleChart A B C hd x).2 =
      (triangleChart A B C hd y).1 + (triangleChart A B C hd y).2 := by
    nlinarith [hsumSq, hx₁, hx₂, hy₁, hy₂]
  apply Prod.ext <;> nlinarith [hre, hsum]


/-- If two arcs cross a triangle from the side `AC` to the side `AB`,
and their endpoint orders on those sides are reversed, then they meet in their interiors.
This is a genuine topological crossing lemma: the proof flattens the two sides to the
real axis by `(x,y) ↦ (x-y,xy)` and applies the alternating-path theorem in a half-plane. -/
theorem triangle_reversed_side_order_forces_interiorMeetWithin
    (A B C : Point) (hd : triangleDet A B C ≠ 0)
    (a b : Arc) (a₀ a₁ b₀ b₁ : ℝ)
    (ha₀ : 0 < a₀) (ha₀₁ : a₀ < a₁) (ha₁ : a₁ < 1)
    (hb₀ : 0 < b₀) (hb₀₁ : b₀ < b₁) (hb₁ : b₁ < 1)
    (haStart : a.toFun a₀ ∈ closedSegment A C)
    (haFinish : a.toFun a₁ ∈ closedSegment A B)
    (hbStart : b.toFun b₀ ∈ closedSegment A C)
    (hbFinish : b.toFun b₁ ∈ closedSegment A B)
    (haStartA : a.toFun a₀ ≠ A) (haStartC : a.toFun a₀ ≠ C)
    (haFinishA : a.toFun a₁ ≠ A) (haFinishB : a.toFun a₁ ≠ B)
    (hbStartA : b.toFun b₀ ≠ A) (hbStartC : b.toFun b₀ ≠ C)
    (hbFinishA : b.toFun b₁ ≠ A) (hbFinishB : b.toFun b₁ ≠ B)
    (haInside : ∀ t ∈ Set.Ioo a₀ a₁, a.toFun t ∈ openTriangle A B C)
    (hbInside : ∀ t ∈ Set.Ioo b₀ b₁, b.toFun t ∈ openTriangle A B C)
    (hLeft : (triangleChart A B C hd (a.toFun a₀)).2 <
      (triangleChart A B C hd (b.toFun b₀)).2)
    (hRight : (triangleChart A B C hd (b.toFun b₁)).1 <
      (triangleChart A B C hd (a.toFun a₁)).1) :
    ∃ u v, u ∈ Set.Ioo a₀ a₁ ∧ v ∈ Set.Ioo b₀ b₁ ∧ a.toFun u = b.toFun v := by
  let pa : I → ℝ := fun s => a₀ + (a₁-a₀)*(s : ℝ)
  let pb : I → ℝ := fun s => b₀ + (b₁-b₀)*(s : ℝ)
  have hpa : Continuous pa := by fun_prop
  have hpb : Continuous pb := by fun_prop
  let APath : C(I, ℂ) := ⟨fun s => triangleWedgeMap A B C hd (a.toFun (pa s)),
    (triangleWedgeMap_continuous A B C hd).comp (a.continuous_toFun.comp hpa)⟩
  let BPath : C(I, ℂ) := ⟨fun s => triangleWedgeMap A B C hd (b.toFun (pb s)),
    (triangleWedgeMap_continuous A B C hd).comp (b.continuous_toFun.comp hpb)⟩
  have hpa0 : pa 0 = a₀ := by simp [pa]
  have hpa1 : pa 1 = a₁ := by simp [pa]
  have hpb0 : pb 0 = b₀ := by simp [pb]
  have hpb1 : pb 1 = b₁ := by simp [pb]
  have hA0 : APath 0 = ((-(triangleChart A B C hd (a.toFun a₀)).2 : ℝ) : ℂ) := by
    simp [APath, hpa0, triangleWedgeMap, triangleChart_sideAC A B C hd haStart]
  have hA1 : APath 1 = ((triangleChart A B C hd (a.toFun a₁)).1 : ℂ) := by
    simp [APath, hpa1, triangleWedgeMap, triangleChart_sideAB A B C hd haFinish]
  have hB0 : BPath 0 = ((-(triangleChart A B C hd (b.toFun b₀)).2 : ℝ) : ℂ) := by
    simp [BPath, hpb0, triangleWedgeMap, triangleChart_sideAC A B C hd hbStart]
  have hB1 : BPath 1 = ((triangleChart A B C hd (b.toFun b₁)).1 : ℂ) := by
    simp [BPath, hpb1, triangleWedgeMap, triangleChart_sideAB A B C hd hbFinish]
  have hAstrict : ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < 1 → 0 < (APath u).im := by
    intro u hu0 hu1
    have hbetween : a₀ < pa u ∧ pa u < a₁ := by
      dsimp [pa]
      constructor <;> nlinarith [hu0, hu1, ha₀₁]
    have hinside := haInside (pa u) ⟨hbetween.1, hbetween.2⟩
    have hchart := (mem_openTriangle_iff_chart A B C (a.toFun (pa u)) hd).mp hinside
    simpa [APath, triangleWedgeMap] using mul_pos hchart.1 hchart.2.1
  have hBstrict : ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < 1 → 0 < (BPath u).im := by
    intro u hu0 hu1
    have hbetween : b₀ < pb u ∧ pb u < b₁ := by
      dsimp [pb]
      constructor <;> nlinarith [hu0, hu1, hb₀₁]
    have hinside := hbInside (pb u) ⟨hbetween.1, hbetween.2⟩
    have hchart := (mem_openTriangle_iff_chart A B C (b.toFun (pb u)) hd).mp hinside
    simpa [BPath, triangleWedgeMap] using mul_pos hchart.1 hchart.2.1
  have hAupper : ∀ s : I, 0 ≤ (APath s).im := by
    intro s
    by_cases hs0 : s = 0
    · subst s
      simp [hA0]
    · by_cases hs1 : s = 1
      · subst s
        simp [hA1]
      · have hsI : 0 < (s : ℝ) ∧ (s : ℝ) < 1 := by
          constructor
          · exact lt_of_le_of_ne s.property.1 (Ne.symm (by intro h; exact hs0 (Subtype.ext h)))
          · exact lt_of_le_of_ne s.property.2 (by intro h; exact hs1 (Subtype.ext h))
        exact (hAstrict s hsI.1 hsI.2).le
  have hBupper : ∀ s : I, 0 ≤ (BPath s).im := by
    intro s
    by_cases hs0 : s = 0
    · subst s
      simp [hB0]
    · by_cases hs1 : s = 1
      · subst s
        simp [hB1]
      · have hsI : 0 < (s : ℝ) ∧ (s : ℝ) < 1 := by
          constructor
          · exact lt_of_le_of_ne s.property.1 (Ne.symm (by intro h; exact hs0 (Subtype.ext h)))
          · exact lt_of_le_of_ne s.property.2 (by intro h; exact hs1 (Subtype.ext h))
        exact (hBstrict s hsI.1 hsI.2).le
  have hxa0 : 0 < (triangleChart A B C hd (a.toFun a₀)).2 :=
    (triangleChart_sideAC_strict A B C hd haStart haStartA haStartC).1
  have hxb0 : 0 < (triangleChart A B C hd (b.toFun b₀)).2 :=
    (triangleChart_sideAC_strict A B C hd hbStart hbStartA hbStartC).1
  have hxa1 : 0 < (triangleChart A B C hd (a.toFun a₁)).1 :=
    (triangleChart_sideAB_strict A B C hd haFinish haFinishA haFinishB).1
  have hxb1 : 0 < (triangleChart A B C hd (b.toFun b₁)).1 :=
    (triangleChart_sideAB_strict A B C hd hbFinish hbFinishA hbFinishB).1
  have hxb1a1 :
      (triangleChart A B C hd (b.toFun b₁)).1 <
      (triangleChart A B C hd (a.toFun a₁)).1 := hRight
  have horder₀ :
      -(triangleChart A B C hd (b.toFun b₀)).2 <
        -(triangleChart A B C hd (a.toFun a₀)).2 := by linarith
  have horder₁ :
      -(triangleChart A B C hd (a.toFun a₀)).2 <
        (triangleChart A B C hd (b.toFun b₁)).1 := by linarith
  have horder₂ :
      (triangleChart A B C hd (b.toFun b₁)).1 <
        (triangleChart A B C hd (a.toFun a₁)).1 := hRight
  obtain ⟨s,t,hmeet⟩ := halfplane_alternating_paths_meet BPath APath
    (-(triangleChart A B C hd (b.toFun b₀)).2)
    (-(triangleChart A B C hd (a.toFun a₀)).2)
    ((triangleChart A B C hd (b.toFun b₁)).1)
    ((triangleChart A B C hd (a.toFun a₁)).1)
    horder₀ horder₁ horder₂ hB0 hB1 hA0 hA1 hBupper hAupper
  have hA_real_endpoint (u : I) (hu : (APath u).im = 0) : u = 0 ∨ u = 1 := by
    by_contra hn
    have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.property.1 (by
      intro h; exact hn (Or.inl (Subtype.ext h.symm)))
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 (by
      intro h; exact hn (Or.inr (Subtype.ext h)))
    have hp := hAstrict u hu0 hu1
    linarith
  have hB_real_endpoint (u : I) (hu : (BPath u).im = 0) : u = 0 ∨ u = 1 := by
    by_contra hn
    have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.property.1 (by
      intro h; exact hn (Or.inl (Subtype.ext h.symm)))
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 (by
      intro h; exact hn (Or.inr (Subtype.ext h)))
    have hp := hBstrict u hu0 hu1
    linarith
  have hs0 : s ≠ 0 := by
    intro hs
    subst s
    have him : (APath t).im = 0 := by
      calc
        (APath t).im = (BPath 0).im := (congrArg Complex.im hmeet).symm
        _ = 0 := by rw [hB0]; simp
    obtain ht | ht := hA_real_endpoint t him
    · subst t
      have h := congrArg Complex.re hmeet
      rw [hB0, hA0] at h
      have heq : -(triangleChart A B C hd (b.toFun b₀)).2 =
          -(triangleChart A B C hd (a.toFun a₀)).2 := by simpa using h
      linarith
    · subst t
      have h := congrArg Complex.re hmeet
      rw [hB0, hA1] at h
      have heq : -(triangleChart A B C hd (b.toFun b₀)).2 =
          (triangleChart A B C hd (a.toFun a₁)).1 := by simpa using h
      linarith
  have hs1 : s ≠ 1 := by
    intro hs
    subst s
    have him : (APath t).im = 0 := by
      calc
        (APath t).im = (BPath 1).im := (congrArg Complex.im hmeet).symm
        _ = 0 := by rw [hB1]; simp
    obtain ht | ht := hA_real_endpoint t him
    · subst t
      have h := congrArg Complex.re hmeet
      rw [hB1, hA0] at h
      have heq : (triangleChart A B C hd (b.toFun b₁)).1 =
          -(triangleChart A B C hd (a.toFun a₀)).2 := by simpa using h
      linarith
    · subst t
      have h := congrArg Complex.re hmeet
      rw [hB1, hA1] at h
      have heq : (triangleChart A B C hd (b.toFun b₁)).1 =
          (triangleChart A B C hd (a.toFun a₁)).1 := by simpa using h
      linarith
  have ht0 : t ≠ 0 := by
    intro ht
    subst t
    have him : (BPath s).im = 0 := by
      calc
        (BPath s).im = (APath 0).im := congrArg Complex.im hmeet
        _ = 0 := by rw [hA0]; simp
    obtain hs | hs := hB_real_endpoint s him
    · subst s
      have h := congrArg Complex.re hmeet
      rw [hB0, hA0] at h
      have heq : -(triangleChart A B C hd (b.toFun b₀)).2 =
          -(triangleChart A B C hd (a.toFun a₀)).2 := by simpa using h
      linarith
    · subst s
      have h := congrArg Complex.re hmeet
      rw [hB1, hA0] at h
      have heq : (triangleChart A B C hd (b.toFun b₁)).1 =
          -(triangleChart A B C hd (a.toFun a₀)).2 := by simpa using h
      linarith
  have ht1 : t ≠ 1 := by
    intro ht
    subst t
    have him : (BPath s).im = 0 := by
      calc
        (BPath s).im = (APath 1).im := congrArg Complex.im hmeet
        _ = 0 := by rw [hA1]; simp
    obtain hs | hs := hB_real_endpoint s him
    · subst s
      have h := congrArg Complex.re hmeet
      rw [hB0, hA1] at h
      have heq : -(triangleChart A B C hd (b.toFun b₀)).2 =
          (triangleChart A B C hd (a.toFun a₁)).1 := by simpa using h
      linarith
    · subst s
      have h := congrArg Complex.re hmeet
      rw [hB1, hA1] at h
      have heq : (triangleChart A B C hd (b.toFun b₁)).1 =
          (triangleChart A B C hd (a.toFun a₁)).1 := by simpa using h
      linarith
  have hs0' : (s : ℝ) ≠ 0 := by intro h; exact hs0 (Subtype.ext h)
  have hs1' : (s : ℝ) ≠ 1 := by intro h; exact hs1 (Subtype.ext h)
  have ht0' : (t : ℝ) ≠ 0 := by intro h; exact ht0 (Subtype.ext h)
  have ht1' : (t : ℝ) ≠ 1 := by intro h; exact ht1 (Subtype.ext h)
  have hsI : 0 < (s : ℝ) ∧ (s : ℝ) < 1 := by
    constructor
    · exact lt_of_le_of_ne s.property.1 (Ne.symm hs0')
    · exact lt_of_le_of_ne s.property.2 hs1'
  have htI : 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
    constructor
    · exact lt_of_le_of_ne t.property.1 (Ne.symm ht0')
    · exact lt_of_le_of_ne t.property.2 ht1'
  let u := pa t
  let v := pb s
  have hu : IsInteriorParam u := by
    dsimp [u, pa]
    constructor <;> nlinarith [htI.1, htI.2, ha₀, ha₁]
  have hv : IsInteriorParam v := by
    dsimp [v, pb]
    constructor <;> nlinarith [hsI.1, hsI.2, hb₀, hb₁]
  have hmap : triangleWedgeMap A B C hd (a.toFun u) =
      triangleWedgeMap A B C hd (b.toFun v) := by
    simpa [APath, BPath, u, v] using hmeet.symm
  have hia := (mem_openTriangle_iff_chart A B C (a.toFun u) hd).mp (haInside u ⟨by
    dsimp [u, pa]; nlinarith [htI.1, htI.2, ha₀₁], by
    dsimp [u, pa]; nlinarith [htI.1, htI.2, ha₀₁]⟩)
  have hib := (mem_openTriangle_iff_chart A B C (b.toFun v) hd).mp (hbInside v ⟨by
    dsimp [v, pb]; nlinarith [hsI.1, hsI.2, hb₀₁], by
    dsimp [v, pb]; nlinarith [hsI.1, hsI.2, hb₀₁]⟩)
  have hpoint : a.toFun u = b.toFun v :=
    triangleWedgeMap_injective A B C hd hia.1.le hia.2.1.le hib.1.le hib.2.1.le hmap
  have hu' : u ∈ Set.Ioo a₀ a₁ := by
    dsimp [u, pa]
    constructor <;> nlinarith [htI.1, htI.2, ha₀₁]
  have hv' : v ∈ Set.Ioo b₀ b₁ := by
    dsimp [v, pb]
    constructor <;> nlinarith [hsI.1, hsI.2, hb₀₁]
  exact ⟨u, v, hu', hv', hpoint⟩


end PSS.Topology
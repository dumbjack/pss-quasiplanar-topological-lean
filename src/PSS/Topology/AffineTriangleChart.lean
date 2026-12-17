module

public import PSS.Topology.PlaneCutTransport

@[expose] public section
noncomputable section
namespace PSS.Topology

/-- Twice signed area of a nondegenerate ordered triangle. -/
def triangleDet (A B C : Point) : ℝ :=
  (B.1-A.1)*(C.2-A.2)-(B.2-A.2)*(C.1-A.1)

def triangleCoordinates (A B C P : Point) : Point :=
  (((P.1-A.1)*(C.2-A.2)-(P.2-A.2)*(C.1-A.1))/triangleDet A B C,
   ((B.1-A.1)*(P.2-A.2)-(B.2-A.2)*(P.1-A.1))/triangleDet A B C)

def triangleCoordinatesInv (A B C P : Point) : Point :=
  (A.1+P.1*(B.1-A.1)+P.2*(C.1-A.1),
   A.2+P.1*(B.2-A.2)+P.2*(C.2-A.2))

def triangleChart (A B C : Point) (hd : triangleDet A B C ≠ 0) : Point ≃ₜ Point where
  toFun := triangleCoordinates A B C
  invFun := triangleCoordinatesInv A B C
  left_inv := by
    intro p
    apply Prod.ext <;>
      simp only [triangleCoordinates,triangleCoordinatesInv] <;>
      field_simp [hd] <;> simp only [triangleDet] <;> ring
  right_inv := by
    intro p
    apply Prod.ext <;>
      simp only [triangleCoordinates,triangleCoordinatesInv] <;>
      field_simp [hd] <;> simp only [triangleDet] <;> ring
  continuous_toFun := by unfold triangleCoordinates; fun_prop
  continuous_invFun := by unfold triangleCoordinatesInv; fun_prop

@[simp] theorem triangleChart_A (A B C : Point) (hd : triangleDet A B C ≠ 0) :
    triangleChart A B C hd A = (0,0) := by
  change triangleCoordinates A B C A = _
  simp [triangleCoordinates]

@[simp] theorem triangleChart_B (A B C : Point) (hd : triangleDet A B C ≠ 0) :
    triangleChart A B C hd B = (1,0) := by
  apply Prod.ext
  · change triangleDet A B C / triangleDet A B C = 1
    exact div_self hd
  · change ((B.1-A.1)*(B.2-A.2)-(B.2-A.2)*(B.1-A.1))/triangleDet A B C = 0
    rw [mul_comm (B.1-A.1),sub_self,zero_div]

@[simp] theorem triangleChart_C (A B C : Point) (hd : triangleDet A B C ≠ 0) :
    triangleChart A B C hd C = (0,1) := by
  apply Prod.ext
  · change ((C.1-A.1)*(C.2-A.2)-(C.2-A.2)*(C.1-A.1))/triangleDet A B C = 0
    rw [mul_comm (C.1-A.1),sub_self,zero_div]
  · change triangleDet A B C / triangleDet A B C = 1
    exact div_self hd

/-- A segment parameterized by affine interpolation. -/
def segmentPoint (A B : Point) (t : ℝ) : Point :=
  ((1-t)*A.1+t*B.1,(1-t)*A.2+t*B.2)

def closedSegment (A B : Point) : Set Point := segmentPoint A B '' Set.Icc (0:ℝ) 1

def openTriangle (A B C : Point) : Set Point :=
  triangleCoordinatesInv A B C '' {p : Point | 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < 1}

theorem triangleChart_segmentPoint (A B C P Q : Point) (hd : triangleDet A B C ≠ 0) (t : ℝ) :
    triangleChart A B C hd (segmentPoint P Q t) =
      segmentPoint (triangleChart A B C hd P) (triangleChart A B C hd Q) t := by
  change triangleCoordinates A B C (segmentPoint P Q t) =
    segmentPoint (triangleCoordinates A B C P) (triangleCoordinates A B C Q) t
  apply Prod.ext <;> simp only [triangleCoordinates,segmentPoint] <;> field_simp [hd] <;> ring


theorem triangleChart_closedSegment (A B C P Q : Point) (hd : triangleDet A B C ≠ 0) :
    triangleChart A B C hd '' closedSegment P Q =
      closedSegment (triangleChart A B C hd P) (triangleChart A B C hd Q) := by
  ext z
  constructor
  · rintro ⟨p,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,(triangleChart_segmentPoint A B C P Q hd t).symm⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨segmentPoint P Q t,⟨t,ht,rfl⟩,triangleChart_segmentPoint A B C P Q hd t⟩

theorem unitSegment_eq_horizontalBase :
    closedSegment (0,0) (1,0) = horizontalBase 0 1 := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    simpa [segmentPoint,horizontalBase] using ht
  · intro hz
    have hx : z.1 ∈ Set.Icc (0:ℝ) 1 := by
      simpa [horizontalBase] using hz.1
    refine ⟨z.1,hx,?_⟩
    apply Prod.ext
    · simp [segmentPoint]
    · have he : z.2 = 0 := hz.2
      simp [segmentPoint,he]

theorem triangleChart_base (A B C : Point) (hd : triangleDet A B C ≠ 0) :
    triangleChart A B C hd '' closedSegment A B = horizontalBase 0 1 := by
  rw [triangleChart_closedSegment,triangleChart_A,triangleChart_B,unitSegment_eq_horizontalBase]

theorem triangleChart_openTriangle (A B C : Point) (hd : triangleDet A B C ≠ 0) :
    triangleChart A B C hd '' openTriangle A B C = horizontalTriangle 0 1 0 1 := by
  let φ := triangleChart A B C hd
  have hstd : {p : Point | 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < 1} = horizontalTriangle 0 1 0 1 := by
    ext z
    simp only [horizontalTriangle,Set.mem_ofPred_eq,mul_zero,one_mul,sub_self,zero_mul,sub_zero,
      zero_sub,neg_mul,one_mul,sub_neg_eq_add]
    tauto
  change φ '' (φ.symm '' _) = _
  have he := plane_image_symm_image φ.symm {p : Point | 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < 1}
  simpa only [Homeomorph.symm_symm, hstd] using he.trans hstd

theorem closedSegment_compact (A B : Point) : IsCompact (closedSegment A B) := by
  apply isCompact_Icc.image
  unfold segmentPoint
  fun_prop


variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

/-- Transport a real triangle return to the reference right triangle. -/
def SideReturn.mapTriangleChart {D : Drawing G} {A B C : Point}
    (R : SideReturn D (closedSegment A B) (openTriangle A B C))
    (hd : triangleDet A B C ≠ 0) :
    SideReturn (D.mapPlane (triangleChart A B C hd))
      (horizontalBase 0 1) (horizontalTriangle 0 1 0 1) where
  edge := R.edge
  J := R.J
  lo_interior := R.lo_interior
  hi_interior := R.hi_interior
  lo_mem := by
    rw [← triangleChart_base A B C hd]
    exact ⟨_, R.lo_mem, rfl⟩
  hi_mem := by
    rw [← triangleChart_base A B C hd]
    exact ⟨_, R.hi_mem, rfl⟩
  inside := by
    intro t ht
    rw [← triangleChart_openTriangle A B C hd]
    exact ⟨_, R.inside t ht, rfl⟩

theorem triangleChart_interior_base {A B C : Point} (hd : triangleDet A B C ≠ 0)
    {z : Point} (hz : z ∈ closedSegment A B) (hA : z ≠ A) (hB : z ≠ B) :
    0 < (triangleChart A B C hd z).1 ∧ (triangleChart A B C hd z).1 < 1 := by
  obtain ⟨t,ht,rfl⟩ := hz
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    intro he
    apply hA
    rw [← he]
    simp [segmentPoint])
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
    intro he
    apply hB
    rw [he]
    simp [segmentPoint])
  rw [triangleChart_segmentPoint,triangleChart_A,triangleChart_B]
  simpa [segmentPoint] using And.intro ht0 ht1

/-- Simultaneous geometric elimination of returns to arbitrary
nondegenerate Euclidean triangle sides, in an already finite transverse
drawing and a compatible closed cut system. -/
theorem no_geometric_triangle_returns
    (D : Drawing G) (K : Set Point)
    (hf : ∀ e, ((D.curve e).cutHitParams K).Finite)
    (P : Type*) (A B C : P → Point) (hd : ∀ i, triangleDet (A i) (B i) (C i) ≠ 0)
    (S : P → Set Point) (hS : ∀ i, IsClosed (S i))
    (hK : ∀ i, K = closedSegment (A i) (B i) ∪ S i)
    (hsep : ∀ i, ∀ z ∈ closedSegment (A i) (B i), z ≠ A i → z ≠ B i → z ∉ S i)
    (hend : ∀ i, ∀ e : Edge G, ∀ t : ℝ, IsInteriorParam t →
      (D.curve e).toFun t ∈ closedSegment (A i) (B i) →
      (D.curve e).toFun t ≠ A i ∧ (D.curve e).toFun t ≠ B i)
    (hvside : ∀ i v, D.vertexPoint v ∉ closedSegment (A i) (B i))
    (hvT : ∀ i v, D.vertexPoint v ∉ openTriangle (A i) (B i) (C i))
    (htrans : ∀ i, (D.mapPlane (triangleChart (A i) (B i) (C i) (hd i))).StrongHorizontalTransverse 0 1) :
    ∃ X : FiniteCutDrawing G K,
      X.val.vertexPoint = D.vertexPoint ∧
      (∀ e f, X.val.Crosses e f → D.Crosses e f) ∧
      X.val.CutGermSubset D K ∧
      ∀ i, IsEmpty (SideReturn X.val (closedSegment (A i) (B i))
        (openTriangle (A i) (B i) (C i))) := by
  let φ : P → Point ≃ₜ Point := fun i => triangleChart (A i) (B i) (C i) (hd i)
  have hbase (i : P) : φ i '' closedSegment (A i) (B i) = horizontalBase 0 1 :=
    triangleChart_base _ _ _ _
  have htri (i : P) : φ i '' openTriangle (A i) (B i) (C i) = horizontalTriangle 0 1 0 1 :=
    triangleChart_openTriangle _ _ _ _
  obtain ⟨X,hv,hc,hg,hno⟩ := no_chart_returns_at_cut_minimum D K hf P φ
    (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun i => φ i '' S i)
    (by intro i; norm_num)
    (fun i => (φ i).isClosedMap _ (hS i))
    (by intro i; rw [hK i,Set.image_union,hbase])
    (by
      intro i z hz hl hr hmem
      obtain ⟨q,hq,rfl⟩ := hmem
      rw [← hbase i] at hz
      obtain ⟨w,hw,he⟩ := hz
      have heq := (φ i).injective he
      subst w
      have hnA : q ≠ A i := by
        intro he; subst q
        change 0 < (triangleChart (A i) (B i) (C i) (hd i) (A i)).1 at hl
        rw [triangleChart_A] at hl
        exact (lt_irrefl _) hl
      have hnB : q ≠ B i := by
        intro he; subst q
        change (triangleChart (A i) (B i) (C i) (hd i) (B i)).1 < 1 at hr
        rw [triangleChart_B] at hr
        exact (lt_irrefl _) hr
      exact hsep i q hw hnA hnB hq)
    (by
      intro i e t ht hm
      rw [← hbase i] at hm
      obtain ⟨z,hz,he⟩ := hm
      have heq : z = (D.curve e).toFun t := (φ i).injective he
      subst z
      exact triangleChart_interior_base (hd i) hz (hend i e t ht hz).1 (hend i e t ht hz).2)
    (by
      intro i v hm
      rw [← hbase i] at hm
      obtain ⟨z,hz,he⟩ := hm
      have heq : z = D.vertexPoint v := (φ i).injective he
      exact hvside i v (heq ▸ hz))
    (by
      intro i v hm
      rw [← htri i] at hm
      obtain ⟨z,hz,he⟩ := hm
      have heq : z = D.vertexPoint v := (φ i).injective he
      exact hvT i v (heq ▸ hz))
    htrans
  refine ⟨X,hv,hc,hg,?_⟩
  intro i
  exact ⟨fun R => (hno i).false (R.mapTriangleChart (hd i))⟩

end PSS.Topology

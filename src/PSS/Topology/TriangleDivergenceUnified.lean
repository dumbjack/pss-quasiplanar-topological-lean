module

public import PSS.Topology.TriangleDivergenceAll
public import PSS.Topology.TrajectoryCrossingOrder

@[expose] public section

noncomputable section
namespace PSS.Topology

/-- Decidable classifier for exit pairs `(da, db)` on `(AC = 0, C = 1, BC = 2)`
that force an interior crossing when `a` enters edge `AB` to the left of `b`
(`x_a < x_b`). -/
def isCrossingExitPair (da db : TriangleExitKind) : Bool :=
  match da.val, db.val with
  | 0, 0 => true  -- both exit AC, reversed exit order (y_b < y_a)
  | 2, 2 => true  -- both exit BC, reversed exit order (y_a < y_b)
  | 2, 0 => true  -- a exits BC, b exits AC
  | 2, 1 => true  -- a exits BC, b reaches C
  | 1, 0 => true  -- a reaches C, b exits AC
  | _, _ => false

@[simp] theorem isCrossingExitPair_00 : isCrossingExitPair 0 0 = true := rfl
@[simp] theorem isCrossingExitPair_22 : isCrossingExitPair 2 2 = true := rfl
@[simp] theorem isCrossingExitPair_20 : isCrossingExitPair 2 0 = true := rfl
@[simp] theorem isCrossingExitPair_21 : isCrossingExitPair 2 1 = true := rfl
@[simp] theorem isCrossingExitPair_10 : isCrossingExitPair 1 0 = true := rfl

/-- Unified exit-pair specification for two arcs `a, b` entering a nondegenerate
triangle `ABC` along edge `AB` with `x_a < x_b`, indexed by `(da, db : TriangleExitKind)`.
Covers all 5 crossing exit pairs `(0, 0), (2, 2), (2, 0), (2, 1), (1, 0)`. -/
inductive TriangleExitSpec
    (A B C : Point) (hd : triangleDet A B C ≠ 0)
    (a b : Arc) (a₁ b₁ : ℝ) :
    TriangleExitKind → TriangleExitKind → Prop
  | ac_ac_rev
      (haFinish : a.toFun a₁ ∈ closedSegment A C)
      (hbFinish : b.toFun b₁ ∈ closedSegment A C)
      (haFinishA : a.toFun a₁ ≠ A) (haFinishC : a.toFun a₁ ≠ C)
      (hbFinishA : b.toFun b₁ ≠ A) (hbFinishC : b.toFun b₁ ≠ C)
      (hExit : (triangleChart A B C hd (b.toFun b₁)).2 <
        (triangleChart A B C hd (a.toFun a₁)).2) :
      TriangleExitSpec A B C hd a b a₁ b₁ 0 0
  | bc_bc_rev
      (haFinish : a.toFun a₁ ∈ closedSegment B C)
      (hbFinish : b.toFun b₁ ∈ closedSegment B C)
      (haFinishB : a.toFun a₁ ≠ B) (haFinishC : a.toFun a₁ ≠ C)
      (hbFinishB : b.toFun b₁ ≠ B) (hbFinishC : b.toFun b₁ ≠ C)
      (hExit : (triangleChart A B C hd (a.toFun a₁)).2 <
        (triangleChart A B C hd (b.toFun b₁)).2) :
      TriangleExitSpec A B C hd a b a₁ b₁ 2 2
  | bc_ac
      (haFinish : a.toFun a₁ ∈ closedSegment B C)
      (hbFinish : b.toFun b₁ ∈ closedSegment A C)
      (haFinishB : a.toFun a₁ ≠ B) (haFinishC : a.toFun a₁ ≠ C)
      (hbFinishA : b.toFun b₁ ≠ A) :
      TriangleExitSpec A B C hd a b a₁ b₁ 2 0
  | bc_c
      (haFinish : a.toFun a₁ ∈ closedSegment B C)
      (hbFinish : b.toFun b₁ ∈ closedSegment A C)
      (haFinishB : a.toFun a₁ ≠ B) (haFinishC : a.toFun a₁ ≠ C)
      (hbFinishA : b.toFun b₁ ≠ A) :
      TriangleExitSpec A B C hd a b a₁ b₁ 2 1
  | c_ac
      (haFinish : a.toFun a₁ = C)
      (hbFinish : b.toFun b₁ ∈ closedSegment A C)
      (hbFinishA : b.toFun b₁ ≠ A) (hbFinishC : b.toFun b₁ ≠ C) :
      TriangleExitSpec A B C hd a b a₁ b₁ 1 0

/-- Every `TriangleExitSpec` corresponds to a crossing exit pair. -/
theorem TriangleExitSpec.isCrossing
    {A B C : Point} {hd : triangleDet A B C ≠ 0}
    {a b : Arc} {a₁ b₁ : ℝ} {da db : TriangleExitKind}
    (h : TriangleExitSpec A B C hd a b a₁ b₁ da db) :
    isCrossingExitPair da db = true := by
  cases h <;> rfl

/-- Unified triangle divergence crossing theorem (T004-F14a):
dispatches over all 5 crossing exit pairs `(0, 0), (2, 2), (2, 0), (2, 1), (1, 0)`
for two continuous arcs entering edge `AB` with `x_a < x_b` and remaining in
`openTriangle A B C` on `(a₀, a₁)` and `(b₀, b₁)`. -/
theorem triangle_divergence_forces_interiorMeet
    (A B C : Point) (hd : triangleDet A B C ≠ 0)
    (a b : Arc) (a₀ a₁ b₀ b₁ : ℝ)
    (da db : TriangleExitKind)
    (ha₀ : 0 < a₀) (ha₀₁ : a₀ < a₁) (ha₁ : a₁ < 1)
    (hb₀ : 0 < b₀) (hb₀₁ : b₀ < b₁) (hb₁ : b₁ < 1)
    (haStart : a.toFun a₀ ∈ closedSegment A B)
    (hbStart : b.toFun b₀ ∈ closedSegment A B)
    (haStartA : a.toFun a₀ ≠ A) (haStartB : a.toFun a₀ ≠ B)
    (hbStartA : b.toFun b₀ ≠ A) (hbStartB : b.toFun b₀ ≠ B)
    (haInside : ∀ t ∈ Set.Ioo a₀ a₁, a.toFun t ∈ openTriangle A B C)
    (hbInside : ∀ t ∈ Set.Ioo b₀ b₁, b.toFun t ∈ openTriangle A B C)
    (hOrder : (triangleChart A B C hd (a.toFun a₀)).1 <
      (triangleChart A B C hd (b.toFun b₀)).1)
    (hspec : TriangleExitSpec A B C hd a b a₁ b₁ da db) :
    ∃ u v, u ∈ Set.Ioo a₀ a₁ ∧ v ∈ Set.Ioo b₀ b₁ ∧ a.toFun u = b.toFun v := by
  cases hspec with
  | ac_ac_rev haF hbF haFA haFC hbFA hbFC hExit =>
    exact triangle_AB_to_AC_reversed_meet A B C hd a b a₀ a₁ b₀ b₁
      ha₀ ha₀₁ ha₁ hb₀ hb₀₁ hb₁ haStart haF hbStart hbF
      haStartA haStartB haFA haFC hbStartA hbStartB hbFA hbFC
      haInside hbInside hOrder hExit
  | bc_bc_rev haF hbF haFB haFC hbFB hbFC hExit =>
    exact triangle_AB_to_BC_reversed_meet A B C hd a b a₀ a₁ b₀ b₁
      ha₀ ha₀₁ ha₁ hb₀ hb₀₁ hb₁ haStart haF hbStart hbF
      haStartA haStartB haFB haFC hbStartA hbStartB hbFB hbFC
      haInside hbInside hOrder hExit
  | bc_ac haF hbF haFB haFC hbFA =>
    exact triangle_AB_to_BC_and_AC_meet A B C hd a b a₀ a₁ b₀ b₁
      ha₀₁ hb₀₁ haStart haF hbStart hbF
      haStartA haStartB haFB haFC hbStartA hbStartB hbFA
      haInside hbInside hOrder
  | bc_c haF hbF haFB haFC hbFA =>
    exact triangle_AB_to_BC_and_AC_meet A B C hd a b a₀ a₁ b₀ b₁
      ha₀₁ hb₀₁ haStart haF hbStart hbF
      haStartA haStartB haFB haFC hbStartA hbStartB hbFA
      haInside hbInside hOrder
  | c_ac haF hbF hbFA hbFC =>
    exact triangle_AB_to_C_and_AC_meet A B C hd a b a₀ a₁ b₀ b₁
      ha₀₁ hb₀₁ haStart haF hbStart hbF
      haStartA haStartB hbStartA hbStartB hbFA hbFC
      haInside hbInside hOrder

/-- Symmetric corollary when `b` enters edge `AB` to the left of `a` (`x_b < x_a`),
covering `(0, 2)`, `(1, 2)`, `(0, 1)`, and reversed `(0, 0)` / `(2, 2)`. -/
theorem triangle_divergence_forces_interiorMeet_symm
    (A B C : Point) (hd : triangleDet A B C ≠ 0)
    (a b : Arc) (a₀ a₁ b₀ b₁ : ℝ)
    (da db : TriangleExitKind)
    (ha₀ : 0 < a₀) (ha₀₁ : a₀ < a₁) (ha₁ : a₁ < 1)
    (hb₀ : 0 < b₀) (hb₀₁ : b₀ < b₁) (hb₁ : b₁ < 1)
    (haStart : a.toFun a₀ ∈ closedSegment A B)
    (hbStart : b.toFun b₀ ∈ closedSegment A B)
    (haStartA : a.toFun a₀ ≠ A) (haStartB : a.toFun a₀ ≠ B)
    (hbStartA : b.toFun b₀ ≠ A) (hbStartB : b.toFun b₀ ≠ B)
    (haInside : ∀ t ∈ Set.Ioo a₀ a₁, a.toFun t ∈ openTriangle A B C)
    (hbInside : ∀ t ∈ Set.Ioo b₀ b₁, b.toFun t ∈ openTriangle A B C)
    (hOrder : (triangleChart A B C hd (b.toFun b₀)).1 <
      (triangleChart A B C hd (a.toFun a₀)).1)
    (hspec : TriangleExitSpec A B C hd b a b₁ a₁ db da) :
    ∃ u v, u ∈ Set.Ioo a₀ a₁ ∧ v ∈ Set.Ioo b₀ b₁ ∧ a.toFun u = b.toFun v := by
  obtain ⟨v, u, hv, hu, heq⟩ :=
    triangle_divergence_forces_interiorMeet A B C hd b a b₀ b₁ a₀ a₁ db da
      hb₀ hb₀₁ hb₁ ha₀ ha₀₁ ha₁ hbStart haStart
      hbStartA hbStartB haStartA haStartB hbInside haInside hOrder hspec
  exact ⟨u, v, hu, hv, heq.symm⟩

end PSS.Topology

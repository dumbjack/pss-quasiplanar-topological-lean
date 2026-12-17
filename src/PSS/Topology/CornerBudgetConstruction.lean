module

public import PSS.Topology.GenericMeshBudgetGlue
public import PSS.Topology.MeshEulerInstantiation

@[expose] public section

namespace PSS.Topology

/-!
# Corner Budget Construction and Planar Triangulation Invariants

This module provides constructive arithmetic witnesses for planar outer-face
triangulations (`PlanarOuterFaceSpec`), invariance lemmas under standard
triangulation moves (boundary growth by diagonal addition, ear clipping,
diagonal flips, and interior vertex splits), explicit charging bounds for
`SubdividedTriangulation`, and constructors for `CornerBudgetCertificate`.
-/

/-- Arithmetic witness for a planar triangulation with outer boundary length `b ≥ 3`,
satisfying Euler's formula `v + f + 1 = e + 2` (counting the unbounded face) and
face-edge double-counting `3 * f + b = 2 * e`. -/
structure PlanarOuterFaceSpec where
  v : ℕ
  f : ℕ
  e : ℕ
  b : ℕ
  hb : 3 ≤ b
  hEuler : v + f + 1 = e + 2
  hDouble : 3 * f + b = 2 * e

namespace PlanarOuterFaceSpec

/-- Exact interior-face bound `f + b + 2 = 2 * v`. -/
theorem face_identity (s : PlanarOuterFaceSpec) : s.f + s.b + 2 = 2 * s.v := by
  have h1 := s.hEuler
  have h2 := s.hDouble
  omega

/-- Exact edge bound `e + b + 3 = 3 * v`. -/
theorem edge_identity (s : PlanarOuterFaceSpec) : s.e + s.b + 3 = 3 * s.v := by
  have h1 := s.hEuler
  have h2 := s.hDouble
  omega

/-- Sharp interior-face upper bound `s.f ≤ 2 * s.v`. -/
theorem faces_le_two_v (s : PlanarOuterFaceSpec) : s.f ≤ 2 * s.v := by
  have h := s.face_identity
  omega

/-- Sharp edge upper bound `s.e ≤ 3 * s.v`. -/
theorem edges_le_three_v (s : PlanarOuterFaceSpec) : s.e ≤ 3 * s.v := by
  have h := s.edge_identity
  omega

/-- Convert a `PlanarOuterFaceSpec` directly into a `MeshResourceBudget`. -/
def toMeshResourceBudget (s : PlanarOuterFaceSpec) : MeshResourceBudget s.e s.f s.v where
  edges_le := by
    have h := s.edge_identity
    omega
  faces_le := by
    have h := s.face_identity
    omega

/-- Improved face slack when the outer boundary has at least 4 edges: `f ≤ 2 * v - 6`. -/
theorem face_slack_of_boundary_ge_four (s : PlanarOuterFaceSpec) (h4 : 4 ≤ s.b) :
    s.f ≤ 2 * s.v - 6 := by
  have h := s.face_identity
  omega

/-- Improved edge slack when the outer boundary has at least 4 edges: `e ≤ 3 * v - 7`. -/
theorem edge_slack_of_boundary_ge_four (s : PlanarOuterFaceSpec) (h4 : 4 ≤ s.b) :
    s.e ≤ 3 * s.v - 7 := by
  have h := s.edge_identity
  omega

/-- Explicit `18 * k^2 * v` charging bound for a `PlanarOuterFaceSpec`. -/
theorem charging_le_18_k2_n (s : PlanarOuterFaceSpec)
    (hv : 3 ≤ s.v) {k : ℕ} (hk : 2 ≤ k) :
    (k - 1) * (2 * s.e) + 6 * k ^ 2 * s.f ≤ 18 * k ^ 2 * s.v := by
  have _ := hv
  have _ := hk
  have he : s.e ≤ 3 * s.v := s.edges_le_three_v
  have hf : s.f ≤ 2 * s.v := s.faces_le_two_v
  have hk_sq : k ≤ k ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_self k
  have hterm1 : (k - 1) * (2 * s.e) ≤ 6 * k ^ 2 * s.v := by
    calc
      (k - 1) * (2 * s.e)
          ≤ k * (2 * (3 * s.v)) := Nat.mul_le_mul (Nat.sub_le k 1) (Nat.mul_le_mul_left 2 he)
      _ = k * (6 * s.v) := by ring
      _ ≤ k ^ 2 * (6 * s.v) := Nat.mul_le_mul_right (6 * s.v) hk_sq
      _ = 6 * k ^ 2 * s.v := by ring
  have hterm2 : 6 * k ^ 2 * s.f ≤ 12 * k ^ 2 * s.v := by
    calc
      6 * k ^ 2 * s.f
          ≤ 6 * k ^ 2 * (2 * s.v) := Nat.mul_le_mul_left (6 * k ^ 2) hf
      _ = 12 * k ^ 2 * s.v := by ring
  calc
    (k - 1) * (2 * s.e) + 6 * k ^ 2 * s.f
        ≤ 6 * k ^ 2 * s.v + 12 * k ^ 2 * s.v := Nat.add_le_add hterm1 hterm2
    _ = 18 * k ^ 2 * s.v := by ring

/-- Explicit `180 * k^2 * v` charging bound for a `PlanarOuterFaceSpec`. -/
theorem charging_le_180_k2_n (s : PlanarOuterFaceSpec)
    (hv : 3 ≤ s.v) {k : ℕ} (hk : 2 ≤ k) :
    (k - 1) * (2 * s.e) + 6 * k ^ 2 * s.f ≤ 180 * k ^ 2 * s.v := by
  have h18 := s.charging_le_18_k2_n hv hk
  calc
    (k - 1) * (2 * s.e) + 6 * k ^ 2 * s.f
        ≤ 18 * k ^ 2 * s.v := h18
    _ ≤ 180 * k ^ 2 * s.v := by
      have h : 18 ≤ 180 := by decide
      exact Nat.mul_le_mul_right s.v (Nat.mul_le_mul_right (k ^ 2) h)

/-! ### 2. Boundary Growth (Diagonal Addition) -/

/-- Adding `d` vertices and `d` triangles along the outer boundary preserves Euler's formula. -/
theorem growBoundary_euler {v f e d : ℕ} (hEuler : v + f + 1 = e + 2) :
    (v + d) + (f + d) + 1 = (e + 2 * d) + 2 := by
  omega

/-- Adding `d` vertices and `d` triangles along the outer boundary preserves double-counting. -/
theorem growBoundary_double_counting {f e b d : ℕ} (hDouble : 3 * f + b = 2 * e) :
    3 * (f + d) + (b + d) = 2 * (e + 2 * d) := by
  omega

/-- Boundary growth by `d` triangles produces a new `PlanarOuterFaceSpec`. -/
def growBoundary (s : PlanarOuterFaceSpec) (d : ℕ) : PlanarOuterFaceSpec where
  v := s.v + d
  f := s.f + d
  e := s.e + 2 * d
  b := s.b + d
  hb := by
    have := s.hb
    omega
  hEuler := growBoundary_euler s.hEuler
  hDouble := growBoundary_double_counting s.hDouble

/-- Boundary growth preserves `MeshResourceBudget`. -/
def growBoundary_toMeshResourceBudget (s : PlanarOuterFaceSpec) (d : ℕ) :
    MeshResourceBudget (s.e + 2 * d) (s.f + d) (s.v + d) :=
  (s.growBoundary d).toMeshResourceBudget

/-! ### 3. Ear Clipping -/

/-- Removing a degree-2 boundary vertex (`v - 1, e - 2, f - 1, b - 1`) preserves Euler's formula. -/
theorem clipEar_euler {v f e : ℕ} (hv : 1 ≤ v) (hf : 1 ≤ f) (he : 2 ≤ e)
    (hEuler : v + f + 1 = e + 2) :
    (v - 1) + (f - 1) + 1 = (e - 2) + 2 := by
  omega

/-- Removing a degree-2 boundary vertex (`v - 1, e - 2, f - 1, b - 1`) preserves double-counting. -/
theorem clipEar_double_counting {f e b : ℕ} (hf : 1 ≤ f) (he : 2 ≤ e) (hb4 : 4 ≤ b)
    (hDouble : 3 * f + b = 2 * e) :
    3 * (f - 1) + (b - 1) = 2 * (e - 2) := by
  omega

/-- Ear clipping produces a smaller `PlanarOuterFaceSpec` when `b ≥ 4`. -/
def clipEar (s : PlanarOuterFaceSpec) (hv : 1 ≤ s.v) (hf : 1 ≤ s.f) (he : 2 ≤ s.e)
    (hb4 : 4 ≤ s.b) : PlanarOuterFaceSpec where
  v := s.v - 1
  f := s.f - 1
  e := s.e - 2
  b := s.b - 1
  hb := by omega
  hEuler := clipEar_euler hv hf he s.hEuler
  hDouble := clipEar_double_counting hf he hb4 s.hDouble

/-- Ear clipping preserves `MeshResourceBudget`. -/
def clipEar_toMeshResourceBudget (s : PlanarOuterFaceSpec) (hv : 1 ≤ s.v) (hf : 1 ≤ s.f)
    (he : 2 ≤ s.e) (hb4 : 4 ≤ s.b) :
    MeshResourceBudget (s.e - 2) (s.f - 1) (s.v - 1) :=
  (s.clipEar hv hf he hb4).toMeshResourceBudget

/-! ### 4. Diagonal Flip Invariance -/

/-- Flipping an interior diagonal leaves all counts unchanged, preserving `PlanarOuterFaceSpec`. -/
def flipDiagonal (s : PlanarOuterFaceSpec) : PlanarOuterFaceSpec where
  v := s.v
  f := s.f
  e := s.e
  b := s.b
  hb := s.hb
  hEuler := s.hEuler
  hDouble := s.hDouble

/-- Diagonal flip preserves `PlanarOuterFaceSpec` for any equal count tuple. -/
def flipDiagonal_of_eq (s : PlanarOuterFaceSpec) {v' f' e' b' : ℕ}
    (hv : v' = s.v) (hf : f' = s.f) (he : e' = s.e) (hb : b' = s.b) :
    PlanarOuterFaceSpec where
  v := v'
  f := f'
  e := e'
  b := b'
  hb := hb ▸ s.hb
  hEuler := by subst hv hf he; exact s.hEuler
  hDouble := by subst hf he hb; exact s.hDouble

/-- Diagonal flip preserves `MeshResourceBudget`. -/
def flipDiagonal_toMeshResourceBudget (s : PlanarOuterFaceSpec) {v' f' e' : ℕ}
    (hv : v' = s.v) (hf : f' = s.f) (he : e' = s.e) :
    MeshResourceBudget e' f' v' := by
  subst hv hf he
  exact s.toMeshResourceBudget

/-! ### 5. Interior Vertex Split -/

/-- Splitting an interior vertex into an edge with two new triangles
(`v + 1, e + 3, f + 2, b`) preserves Euler's formula. -/
theorem vertex_split_preserves_euler {v f e : ℕ} (hEuler : v + f + 1 = e + 2) :
    (v + 1) + (f + 2) + 1 = (e + 3) + 2 := by
  omega

/-- Splitting an interior vertex into an edge with two new triangles
(`v + 1, e + 3, f + 2, b`) preserves double-counting. -/
theorem vertex_split_preserves_double_counting {f e b : ℕ} (hDouble : 3 * f + b = 2 * e) :
    3 * (f + 2) + b = 2 * (e + 3) := by
  omega

/-- Interior vertex split produces a new `PlanarOuterFaceSpec`. -/
def splitVertex (s : PlanarOuterFaceSpec) : PlanarOuterFaceSpec where
  v := s.v + 1
  f := s.f + 2
  e := s.e + 3
  b := s.b
  hb := s.hb
  hEuler := vertex_split_preserves_euler s.hEuler
  hDouble := vertex_split_preserves_double_counting s.hDouble

/-- Interior vertex split preserves `MeshResourceBudget`. -/
def splitVertex_toMeshResourceBudget (s : PlanarOuterFaceSpec) :
    MeshResourceBudget (s.e + 3) (s.f + 2) (s.v + 1) :=
  s.splitVertex.toMeshResourceBudget

end PlanarOuterFaceSpec

/-! ### 6. Charging Bound for `SubdividedTriangulation` -/

/-- Combine `SubdividedTriangulation.budget_of_boundary_ge_three` with
`oriented_side_charging_of_budget` to obtain both `60 * k^2 * |V|` and
`180 * k^2 * |V|` bounds. -/
theorem SubdividedTriangulation.charging_bound_of_boundary_ge_three
    {V F E : Type*} [Fintype V] [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
    (s : SubdividedTriangulation V F E) (hbd : 3 ≤ s.bd_card)
    {k : ℕ} (hk : 2 ≤ k) (hV : 1 ≤ Fintype.card V) :
    ((k - 1) * (2 * Fintype.card E) + 6 * k ^ 2 * Fintype.card F ≤
        60 * k ^ 2 * Fintype.card V) ∧
    ((k - 1) * (2 * Fintype.card E) + 6 * k ^ 2 * Fintype.card F ≤
        180 * k ^ 2 * Fintype.card V) := by
  have hb := oriented_side_charging_of_budget (k := k)
    (s.budget_of_boundary_ge_three hbd) hV (by omega)
  refine ⟨hb.1, ?_⟩
  exact le_trans hb.1 (Nat.mul_le_mul_right (Fintype.card V)
    (Nat.mul_le_mul_right (k ^ 2) (by decide : 60 ≤ 180)))

/-! ### 7 & 8. `CornerBudgetCertificate` Construction -/

/-- Construct a `CornerBudgetCertificate V` from an upper bound `c` on the number
of corners satisfying `2 * c ≤ 3 * Fintype.card V + 1`. -/
def cornerBudgetCertificate_of_card_le
    {V : Type*} [LinearOrder V] [Fintype V] {c : ℕ}
    (hcard : Fintype.card (GenericTriangleSystem.Corner (V := V)) ≤ c)
    (hc : 2 * c ≤ 3 * Fintype.card V + 1) :
    CornerBudgetCertificate V where
  hc := by omega

/-- Nonemptiness of `CornerBudgetCertificate V` under the same arithmetic condition. -/
theorem CornerBudgetCertificate.nonempty_of_le
    {V : Type*} [LinearOrder V] [Fintype V] {c : ℕ}
    (hcard : Fintype.card (GenericTriangleSystem.Corner (V := V)) ≤ c)
    (hc : 2 * c ≤ 3 * Fintype.card V + 1) :
    Nonempty (CornerBudgetCertificate V) :=
  ⟨cornerBudgetCertificate_of_card_le hcard hc⟩

end PSS.Topology

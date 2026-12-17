module

public import PSS.Topology.GlobalMeshCoverageAssembly
public import PSS.Topology.EulerResourceBounds

@[expose] public section

namespace PSS.Topology

structure MeshResourceBudget (M T V : ℕ) : Prop where
  edges_le : M ≤ 9 * V + 3
  faces_le : T ≤ 5 * V + 1

namespace MeshResourceBudget

theorem closed_euler_exact_bounds {M T V : ℕ}
    (hV : 3 ≤ V) (hEuler : V + T = M + 2) (hdouble : 3 * T ≤ 2 * M) :
    T ≤ 2 * V - 4 ∧ M ≤ 3 * V - 6 := by omega

theorem of_closed_euler {M T V : ℕ}
    (hV : 3 ≤ V) (hEuler : V + T = M + 2) (hdouble : 3 * T ≤ 2 * M) :
    MeshResourceBudget M T V where
  edges_le := by have := (closed_euler_exact_bounds hV hEuler hdouble).2; omega
  faces_le := by have := (closed_euler_exact_bounds hV hEuler hdouble).1; omega

theorem outer_triangle_euler_exact_bounds {M T V : ℕ}
    (hV : 3 ≤ V) (hEuler : V + (T + 1) = M + 2) (hdouble : 3 * T + 3 ≤ 2 * M) :
    T ≤ 2 * V - 5 ∧ M ≤ 3 * V - 6 := by omega

theorem of_outer_triangle_euler {M T V : ℕ}
    (hV : 3 ≤ V) (hEuler : V + (T + 1) = M + 2) (hdouble : 3 * T + 3 ≤ 2 * M) :
    MeshResourceBudget M T V where
  edges_le := by have := (outer_triangle_euler_exact_bounds hV hEuler hdouble).2; omega
  faces_le := by have := (outer_triangle_euler_exact_bounds hV hEuler hdouble).1; omega

theorem of_linear_corner_bounds {M T V cornerCount : ℕ}
    (hc : cornerCount ≤ (3 * V) / 2)
    (hM : M ≤ 6 * cornerCount) (hT : T ≤ 2 * cornerCount) :
    MeshResourceBudget M T V where
  edges_le := by omega
  faces_le := by omega

theorem of_affine_corner_bounds {M T V cM dM cT dT : ℕ}
    (hM : M ≤ cM * V + dM) (hT : T ≤ cT * V + dT)
    (hcM : cM ≤ 9) (hdM : dM ≤ 3) (hcT : cT ≤ 5) (hdT : dT ≤ 1) :
    MeshResourceBudget M T V where
  edges_le := by have := Nat.mul_le_mul_right V hcM; omega
  faces_le := by have := Nat.mul_le_mul_right V hcT; omega

theorem of_generic_mesh_bounds {V M T c : ℕ}
    (hM : M ≤ 6 * c) (hT : T ≤ 2 * c) (hc : 2 * c ≤ 3 * V + 1) :
    MeshResourceBudget M T V where
  edges_le := by omega
  faces_le := by omega

theorem mono {M M' T T' V V' : ℕ}
    (h : MeshResourceBudget M T V) (hM : M' ≤ M) (hT : T' ≤ T) (hV : V ≤ V') :
    MeshResourceBudget M' T' V' where
  edges_le := by have := h.edges_le; omega
  faces_le := by have := h.faces_le; omega

theorem oriented_side_card_le {M T V : ℕ} (h : MeshResourceBudget M T V) :
    2 * M ≤ 2 * (9 * V + 3) := by have := h.edges_le; omega

end MeshResourceBudget

theorem general_euler_face_edge_bounds {v f e b : ℕ}
    (hb : 3 ≤ b) (hEuler : v + f + 1 = e + 2) (hdouble : 3 * f + b = 2 * e) :
    f + b = 2 * v - 2 ∧ e + b = 3 * v - 3 ∧ f ≤ 2 * v - 5 ∧ e ≤ 3 * v - 6 := by omega

theorem general_euler_resource_budget {v f e b : ℕ}
    (hb : 3 ≤ b) (hEuler : v + f + 1 = e + 2) (hdouble : 3 * f + b = 2 * e) :
    MeshResourceBudget e f v where
  edges_le := by have := general_euler_face_edge_bounds hb hEuler hdouble; omega
  faces_le := by have := general_euler_face_edge_bounds hb hEuler hdouble; omega

theorem oriented_side_charging_of_budget {M T V k : ℕ}
    (h : MeshResourceBudget M T V) (hV : 1 ≤ V) (hk : 1 ≤ k) :
    (k - 1) * (2 * M) + 6 * k ^ 2 * T ≤ 60 * k ^ 2 * V ∧
      3 * ((k - 1) * (2 * M) + 6 * k ^ 2 * T) ≤ 180 * k ^ 2 * V := by
  have hM : M ≤ 12 * V := by have := h.edges_le; omega
  have hT : T ≤ 6 * V := by have := h.faces_le; omega
  have hkm : k - 1 ≤ k ^ 2 := by
    have hk2 : k ≤ k ^ 2 := by calc k = k * 1 := by ring
      _ ≤ k * k := Nat.mul_le_mul_left k hk
      _ = k ^ 2 := by ring
    omega
  have h1 : (k - 1) * (2 * M) ≤ k ^ 2 * (24 * V) := Nat.mul_le_mul hkm (by omega)
  have h2 : 6 * k ^ 2 * T ≤ 6 * k ^ 2 * (6 * V) := Nat.mul_le_mul_left (6 * k ^ 2) hT
  have hmain : (k - 1) * (2 * M) + 6 * k ^ 2 * T ≤ 60 * k ^ 2 * V := by
    calc (k - 1) * (2 * M) + 6 * k ^ 2 * T
        ≤ k ^ 2 * (24 * V) + 6 * k ^ 2 * (6 * V) := Nat.add_le_add h1 h2
      _ = 60 * k ^ 2 * V := by ring
  exact ⟨hmain, by calc 3 * ((k - 1) * (2 * M) + 6 * k ^ 2 * T) ≤ 3 * (60 * k ^ 2 * V) := Nat.mul_le_mul_left 3 hmain
      _ = 180 * k ^ 2 * V := by ring⟩

structure SubdividedTriangulation (V F E : Type*)
    [Fintype V] [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E] where
  mesh : TriangulatedSideMesh F E
  bd_card : ℕ
  hbd_eq : Fintype.card {q : E × Fin 2 // mesh.IsBoundarySide q} = bd_card
  hEuler :
    Fintype.card V + Fintype.card F + (if bd_card = 0 then 0 else 1) = Fintype.card E + 2

namespace SubdividedTriangulation

variable {V F E : Type*} [Fintype V] [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]

theorem double_counting (S : SubdividedTriangulation V F E) :
    3 * Fintype.card F + S.bd_card = 2 * Fintype.card E := by
  simpa [S.hbd_eq] using S.mesh.three_mul_face_card_add_boundary_card_eq_two_mul_edge_card

theorem budget_of_closed (S : SubdividedTriangulation V F E)
    (hbd0 : S.bd_card = 0) (hV : 3 ≤ Fintype.card V) :
    MeshResourceBudget (Fintype.card E) (Fintype.card F) (Fintype.card V) := by
  have hE : Fintype.card V + Fintype.card F = Fintype.card E + 2 := by simpa [hbd0] using S.hEuler
  have hD : 3 * Fintype.card F ≤ 2 * Fintype.card E := by have := S.double_counting; omega
  exact MeshResourceBudget.of_closed_euler hV hE hD

theorem budget_of_boundary_ge_three (S : SubdividedTriangulation V F E)
    (hbd3 : 3 ≤ S.bd_card) :
    MeshResourceBudget (Fintype.card E) (Fintype.card F) (Fintype.card V) := by
  have hne : S.bd_card ≠ 0 := by omega
  have hE : Fintype.card V + Fintype.card F + 1 = Fintype.card E + 2 := by simpa [hne] using S.hEuler
  exact general_euler_resource_budget hbd3 hE S.double_counting

end SubdividedTriangulation

theorem TriangulatedSideMesh.card_faces_of_connected_closure
    {F E : Type*} [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
    (mesh : TriangulatedSideMesh F E) (S : Finset F)
    (hconn : ∀ f₁ f₂ : F, Relation.ReflTransGen mesh.faceAdj f₁ f₂)
    (hne : S.Nonempty)
    (hclosed : ∀ f₁ f₂ : F, f₁ ∈ S → mesh.faceAdj f₁ f₂ → f₂ ∈ S) :
    3 * S.card + Fintype.card {q : E × Fin 2 // mesh.IsBoundarySide q} = 2 * Fintype.card E := by
  have hUniv : S = Finset.univ :=
    mesh.eq_univ_of_nonempty_closed_connected hconn S hne hclosed
  rw [hUniv, Finset.card_univ]
  exact mesh.three_mul_face_card_add_boundary_card_eq_two_mul_edge_card

end PSS.Topology

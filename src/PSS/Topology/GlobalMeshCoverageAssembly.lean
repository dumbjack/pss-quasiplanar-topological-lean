module

public import PSS.Topology.EmptyTriangleCoverage
public import PSS.Topology.MeshLinearResources

@[expose] public section

namespace PSS.Topology

structure TriangulatedSideMesh (F E : Type*) [Fintype F] [Fintype E] where
  bd : F → Fin 3 → E × Fin 2
  hbd : Function.Injective (fun p : F × Fin 3 => bd p.1 p.2)

variable {F E : Type*} [Fintype F] [Fintype E] (M : TriangulatedSideMesh F E)

private lemma flipOrientedSide_flip {α : Type*} (q : α × Fin 2) :
    flipOrientedSide (flipOrientedSide q) = q := by
  rcases q with ⟨a, b⟩
  fin_cases b <;> simp [flipOrientedSide]

def TriangulatedSideMesh.faceAdj (f₁ f₂ : F) : Prop :=
  ∃ i j : Fin 3, flipOrientedSide (M.bd f₁ i) = M.bd f₂ j

theorem TriangulatedSideMesh.faceAdj_symm {f₁ f₂ : F} (h : M.faceAdj f₁ f₂) :
    M.faceAdj f₂ f₁ := by
  rcases h with ⟨i, j, hij⟩
  exact ⟨j, i, by rw [← hij, flipOrientedSide_flip]⟩

theorem TriangulatedSideMesh.faceAdj_irrefl
    (no_self_fold : ∀ (f : F) (i j : Fin 3), flipOrientedSide (M.bd f i) ≠ M.bd f j)
    (f : F) : ¬ M.faceAdj f f := by
  rintro ⟨i, j, hij⟩
  exact no_self_fold f i j hij

theorem TriangulatedSideMesh.eq_univ_of_nonempty_closed_connected [DecidableEq F]
    (hconn : ∀ f₁ f₂ : F, Relation.ReflTransGen M.faceAdj f₁ f₂)
    (S : Finset F) (hne : S.Nonempty)
    (hclosed : ∀ f₁ f₂ : F, f₁ ∈ S → M.faceAdj f₁ f₂ → f₂ ∈ S) :
    S = Finset.univ := by
  rcases hne with ⟨f₀, hf₀⟩
  apply Finset.eq_univ_iff_forall.mpr
  intro f
  have hwalk := hconn f₀ f
  induction hwalk with
  | refl => exact hf₀
  | tail _ hadj ih => exact hclosed _ _ ih hadj

def TriangulatedSideMesh.IsBoundarySide (q : E × Fin 2) : Prop :=
  ¬ ∃ (f : F) (i : Fin 3), M.bd f i = q

instance [DecidableEq E] : DecidablePred M.IsBoundarySide := fun q =>
  inferInstanceAs (Decidable (¬ ∃ (f : F) (i : Fin 3), M.bd f i = q))

theorem TriangulatedSideMesh.bd_image_card [DecidableEq E] :
    (Finset.univ.image (fun p : F × Fin 3 => M.bd p.1 p.2)).card = 3 * Fintype.card F := by
  rw [Finset.card_image_of_injective Finset.univ M.hbd]
  simp [mul_comm]

theorem TriangulatedSideMesh.three_mul_face_card_add_boundary_card_eq_two_mul_edge_card
    [DecidableEq E] :
    3 * Fintype.card F + Fintype.card {q : E × Fin 2 // M.IsBoundarySide q} =
      2 * Fintype.card E := by
  let S : Finset (E × Fin 2) := Finset.univ.image (fun p : F × Fin 3 => M.bd p.1 p.2)
  have hS_card : S.card = 3 * Fintype.card F := M.bd_image_card
  have hcompl_card : Sᶜ.card = Fintype.card {q : E × Fin 2 // M.IsBoundarySide q} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨q, hq⟩ => ⟨q, ?_⟩
        invFun := fun ⟨q, hq⟩ => ⟨q, ?_⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    · rintro ⟨f, i, rfl⟩
      exact (Finset.mem_compl.mp hq) (Finset.mem_image.mpr ⟨(f, i), Finset.mem_univ _, rfl⟩)
    · rw [Finset.mem_compl]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨⟨f, i⟩, _, hf⟩
      exact hq ⟨f, i, hf⟩
  have hsum : S.card + Sᶜ.card = Fintype.card (E × Fin 2) := by
    rw [Finset.card_compl, Nat.add_sub_of_le (Finset.card_le_univ S)]
  have horient : Fintype.card (E × Fin 2) = 2 * Fintype.card E := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  omega

theorem TriangulatedSideMesh.closed_three_mul_face_card_eq_two_mul_edge_card [DecidableEq E]
    (hsurj : Function.Surjective (fun p : F × Fin 3 => M.bd p.1 p.2)) :
    3 * Fintype.card F = 2 * Fintype.card E := by
  have h := M.three_mul_face_card_add_boundary_card_eq_two_mul_edge_card
  haveI : IsEmpty {q : E × Fin 2 // M.IsBoundarySide q} :=
    ⟨fun ⟨q, hq⟩ => let ⟨⟨f, i⟩, hf⟩ := hsurj q; hq ⟨f, i, hf⟩⟩
  have hz : Fintype.card {q : E × Fin 2 // M.IsBoundarySide q} = 0 := Fintype.card_eq_zero
  omega

theorem TriangulatedSideMesh.outer_triangle_three_mul_face_card_add_three_eq_two_mul_edge_card
    [DecidableEq E]
    (hbd3 : Fintype.card {q : E × Fin 2 // M.IsBoundarySide q} = 3) :
    3 * Fintype.card F + 3 = 2 * Fintype.card E := by
  have h := M.three_mul_face_card_add_boundary_card_eq_two_mul_edge_card
  omega

theorem TriangulatedSideMesh.closed_euler_bounds {v : ℕ} [DecidableEq E]
    (hsurj : Function.Surjective (fun p : F × Fin 3 => M.bd p.1 p.2))
    (heuler : v + Fintype.card F = Fintype.card E + 2) :
    Fintype.card F = 2 * v - 4 ∧ Fintype.card E = 3 * v - 6 := by
  have hdouble := M.closed_three_mul_face_card_eq_two_mul_edge_card hsurj
  exact ⟨by omega, by omega⟩

theorem TriangulatedSideMesh.outer_triangle_euler_bounds {v : ℕ} [DecidableEq E]
    (hbd3 : Fintype.card {q : E × Fin 2 // M.IsBoundarySide q} = 3)
    (heuler : v + (Fintype.card F + 1) = Fintype.card E + 2) :
    Fintype.card F = 2 * v - 5 ∧ Fintype.card E = 3 * v - 6 := by
  have hdouble := M.outer_triangle_three_mul_face_card_add_three_eq_two_mul_edge_card hbd3
  exact ⟨by omega, by omega⟩

end PSS.Topology

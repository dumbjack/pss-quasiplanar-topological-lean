module

public import PSS.Topology.ActualPassagePairBundle
public import PSS.Topology.PairResourcesAssembly

@[expose] public section

/-!
# Actual Face Six-Pair Bridge

Connects the triangle pair-index combinatorics (`Fin 6 ≃ { p : Fin 3 × Fin 3 // p.1 ≠ p.2 }`)
to `OrientedFacePairBundle` and multi-face families of `ActualPassagePairBundle.FaceSixPairSpec`.

All theorems are proved without `sorry`, `admit`, or custom axioms.
-/

open scoped BigOperators

namespace PSS.Topology

open ActualPassagePairBundle

/-- Maps each face to its three indexed side resources. -/
def FaceResourceMap (Faces R : Type*) := Faces → Fin 3 → R

/-- For any face `f` and pair index `i : Fin 6`, the incoming and outgoing side indices
are distinct. -/
theorem facePair_side_ne {Faces : Type*} (_f : Faces) (i : Fin 6) :
    triangleInSide i ≠ triangleOutSide i :=
  trianglePairIndex_ne i

/-- If a face's side assignment `faceSide f : Fin 3 → R` is injective, then every pair index
`i : Fin 6` connects two distinct resources on that face. -/
theorem facePair_distinct_sides_of_injective
    {Faces R : Type*} (faceSide : FaceResourceMap Faces R)
    (f : Faces) (hinj : Function.Injective (faceSide f)) (i : Fin 6) :
    faceSide f (triangleInSide i) ≠ faceSide f (triangleOutSide i) := by
  intro h
  exact facePair_side_ne f i (hinj h)

/-- For any two distinct side indices `r ≠ s` in `Fin 3`, there is a unique pair index
`i : Fin 6` connecting `r` to `s`. -/
theorem exists_unique_pair_index_for_ordered_sides
    (r s : Fin 3) (h : r ≠ s) :
    ∃! i : Fin 6, triangleInSide i = r ∧ triangleOutSide i = s :=
  trianglePairIndex_exists_unique r s h

/-- Constructs an `OrientedFacePairBundle D R Faces E` from a `system`, a `faceSide` map,
and a provider of `SidePairData` and `PaperPairCondition` indexed by ordered distinct pairs
`(r, s)` with `r ≠ s`. -/
def mkOrientedFacePairBundle_from_ordered
    {V : Type*} [LinearOrder V] {G : SimpleGraph V} {D : Drawing G}
    {R Faces : Type*} {E : R → Type*} [∀ r, Fintype (E r)]
    (system : ∀ r, TwoOrderCrossingSystem D (E r))
    (faceSide : FaceResourceMap Faces R)
    (mkPair :
      (f : Faces) → (r s : Fin 3) → r ≠ s →
        SidePairData (system (faceSide f r)) (system (faceSide f s)))
    (hPair :
      (f : Faces) → (r s : Fin 3) → (h : r ≠ s) →
        (mkPair f r s h).PaperPairCondition) :
    OrientedFacePairBundle D R Faces E where
  system := system
  faceSide := faceSide
  pair := fun f i =>
    mkPair f (triangleInSide i) (triangleOutSide i) (trianglePairIndex_ne i)
  pair_condition := fun f i =>
    hPair f (triangleInSide i) (triangleOutSide i) (trianglePairIndex_ne i)

/-- The total number of `(face, pairIndex)` slots in an `OrientedFacePairBundle`
is `6 * Fintype.card Faces`. -/
theorem OrientedFacePairBundle.pair_card_le_six_mul_faces
    {V : Type*} [LinearOrder V] {G : SimpleGraph V} {D : Drawing G}
    {R Faces : Type*} {E : R → Type*} [∀ r, Fintype (E r)] [Fintype Faces]
    (_B : OrientedFacePairBundle D R Faces E) :
    Fintype.card (Faces × Fin 6) = 6 * Fintype.card Faces := by
  simp [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

/-- On a single face equipped with a `FaceSixPairSpec`, the two directional finsets
for each side `s : Fin 3` sum to `Fintype.card (sideEvent s)`, and summing across
all three sides equals `∑ s : Fin 3, Fintype.card (sideEvent s)`. -/
theorem FaceSixPairSpec.to_side_total_le
    (spec : FaceSixPairSpec) :
    (∀ s : Fin 3,
      (spec.sideDirFinset s false).card + (spec.sideDirFinset s true).card =
        Fintype.card (spec.sideEvent s)) ∧
    (∑ s : Fin 3,
      ((spec.sideDirFinset s false).card + (spec.sideDirFinset s true).card)) =
        ∑ s : Fin 3, Fintype.card (spec.sideEvent s) := by
  have hside : ∀ s : Fin 3,
      (spec.sideDirFinset s false).card + (spec.sideDirFinset s true).card =
        Fintype.card (spec.sideEvent s) := by
    intro s
    rw [spec.sideDirFinset_false_eq_left s, spec.sideDirFinset_true_eq_right s]
    exact (spec.partition s).card_add_eq
  refine ⟨hside, ?_⟩
  exact Finset.sum_congr rfl fun s _ => hside s

/-- A family assigning a `FaceSixPairSpec` to every face in a finite face type `Faces`. -/
structure MultiFaceSixPairFamily.{u} (Faces : Type*) [Fintype Faces] where
  spec : Faces → FaceSixPairSpec.{u}

namespace MultiFaceSixPairFamily

variable {Faces : Type*} [Fintype Faces]

/-- Total incoming passage count equals total outgoing passage count summed over
all faces and all six ordered side pairs per face. -/
theorem total_passage_symmetry (F : MultiFaceSixPairFamily Faces) :
    (∑ f : Faces, ∑ i : Fin 6,
      ((F.spec f).sideDirFinset (triangleInSide i) ((F.spec f).dIn i)).card) =
      ∑ f : Faces, ∑ i : Fin 6,
        ((F.spec f).sideDirFinset (triangleOutSide i) ((F.spec f).dOut i)).card := by
  refine Finset.sum_congr rfl ?_
  intro f _
  exact (F.spec f).total_in_card_eq_total_out_card

/-- Every face and every pair index `i : Fin 6` satisfies `PaperPairCondition`
on both incoming and outgoing subsets. -/
theorem all_pairs_paperPairCondition (F : MultiFaceSixPairFamily Faces) :
    ∀ (f : Faces) (i : Fin 6),
      ActualSideOrderAgreement.PaperPairCondition
        ((F.spec f).rank (triangleInSide i))
        ((F.spec f).sideDirFinset (triangleInSide i) ((F.spec f).dIn i)) ∧
      ActualSideOrderAgreement.PaperPairCondition
        ((F.spec f).rank (triangleOutSide i))
        ((F.spec f).sideDirFinset (triangleOutSide i) ((F.spec f).dOut i)) := by
  intro f i
  exact (F.spec f).paperPairCondition_all i

/-- Every face and every pair index `i : Fin 6` preserves strict rank order
across its passage equivalence. -/
theorem all_pairs_order_agreement (F : MultiFaceSixPairFamily Faces) :
    ∀ (f : Faces) (i : Fin 6)
      (x₁ x₂ : { x : (F.spec f).sideEvent (triangleInSide i) //
        ((F.spec f).partition (triangleInSide i)).dirOf x = (F.spec f).dIn i }),
      (F.spec f).rank (triangleInSide i) x₁.1 < (F.spec f).rank (triangleInSide i) x₂.1 ↔
        (F.spec f).rank (triangleOutSide i) ((F.spec f).equiv i x₁).1 <
          (F.spec f).rank (triangleOutSide i) ((F.spec f).equiv i x₂).1 := by
  intro f i x₁ x₂
  exact (F.spec f).order_agreement i x₁ x₂

end MultiFaceSixPairFamily

end PSS.Topology

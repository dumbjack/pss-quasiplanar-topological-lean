module

public import PSS.Topology.OrientedSideSystemBridge
public import PSS.Topology.TriangleDivergenceUnified

@[expose] public section

noncomputable section
namespace PSS.Topology

abbrev StepRule (Side : Type*) := Side → ℝ → Option (Side × ℝ × Bool)

def traceFromStep {Side : Type*} :
    ℕ → StepRule Side → Side → ℝ → TrajPath Side
  | 0, _, s, p => TrajPath.apex s p
  | n + 1, step, s, p =>
      match step s p with
      | none => TrajPath.apex s p
      | some (s', p', dir) => TrajPath.step s p dir (traceFromStep n step s' p')

@[simp]
theorem traceFromStep_zero {Side : Type*} (step : StepRule Side) (s : Side) (p : ℝ) :
    traceFromStep 0 step s p = TrajPath.apex s p := rfl

@[simp]
theorem traceFromStep_succ_none {Side : Type*} (n : ℕ) (step : StepRule Side)
    (s : Side) (p : ℝ) (h : step s p = none) :
    traceFromStep (n + 1) step s p = TrajPath.apex s p := by
  simp [traceFromStep, h]

@[simp]
theorem traceFromStep_succ_some {Side : Type*} (n : ℕ) (step : StepRule Side)
    (s s' : Side) (p p' : ℝ) (dir : Bool) (h : step s p = some (s', p', dir)) :
    traceFromStep (n + 1) step s p =
      TrajPath.step s p dir (traceFromStep n step s' p') := by
  simp [traceFromStep, h]

@[simp]
theorem headSide_traceFromStep {Side : Type*} (fuel : ℕ) (step : StepRule Side)
    (s : Side) (p : ℝ) :
    (traceFromStep fuel step s p).headSide = s := by
  cases fuel with
  | zero => rfl
  | succ n =>
    cases h : step s p with
    | none => simp [traceFromStep, h]; rfl
    | some val =>
      rcases val with ⟨s', p', dir⟩
      simp [traceFromStep, h]; rfl

@[simp]
theorem headPos_traceFromStep {Side : Type*} (fuel : ℕ) (step : StepRule Side)
    (s : Side) (p : ℝ) :
    (traceFromStep fuel step s p).headPos = p := by
  cases fuel with
  | zero => rfl
  | succ n =>
    cases h : step s p with
    | none => simp [traceFromStep, h]; rfl
    | some val =>
      rcases val with ⟨s', p', dir⟩
      simp [traceFromStep, h]; rfl

theorem traceFromStep_key_injective_of_pos_injective
    {Side α : Type*} (fuel : ℕ) (step : StepRule Side) (s : Side)
    (pos : α → ℝ) (hpos : Function.Injective pos)
    (hkey_head : ∀ t₁ t₂ : TrajPath Side, t₁.key = t₂.key → t₁.headPos = t₂.headPos) :
    Function.Injective (fun a => (traceFromStep fuel step s (pos a)).key) := by
  intro a b hab
  apply hpos
  have h := hkey_head _ _ hab
  simpa [headPos_traceFromStep] using h

structure StepCompatible {Side : Type*} (step : StepRule Side) : Prop where
  dir_mono : ∀ {s : Side} {p₁ p₂ : ℝ} {s₁' s₂' : Side} {p₁' p₂' : ℝ} {d₁ d₂ : Bool},
    p₁ < p₂ →
    step s p₁ = some (s₁', p₁', d₁) →
    step s p₂ = some (s₂', p₂', d₂) →
    d₁ = true → d₂ = true
  nextSide_eq : ∀ {s : Side} {p₁ p₂ : ℝ} {s₁' s₂' : Side} {p₁' p₂' : ℝ} {d : Bool},
    step s p₁ = some (s₁', p₁', d) →
    step s p₂ = some (s₂', p₂', d) →
    s₁' = s₂'
  nextPos_strictMono : ∀ {s : Side} {p₁ p₂ : ℝ} {s' : Side} {p₁' p₂' : ℝ} {d : Bool},
    p₁ < p₂ →
    step s p₁ = some (s', p₁', d) →
    step s p₂ = some (s', p₂', d) →
    p₁' < p₂'

theorem StepCompatible.nextPos_ne {Side : Type*} {step : StepRule Side}
    (hstep : StepCompatible step)
    {s s' : Side} {p₁ p₂ p₁' p₂' : ℝ} {d : Bool}
    (h₁ : step s p₁ = some (s', p₁', d))
    (h₂ : step s p₂ = some (s', p₂', d))
    (hneq : p₁ ≠ p₂) : p₁' ≠ p₂' := by
  rcases lt_trichotomy p₁ p₂ with hlt | heq | hgt
  · exact ne_of_lt (hstep.nextPos_strictMono hlt h₁ h₂)
  · exact absurd heq hneq
  · exact ne_of_gt (hstep.nextPos_strictMono hgt h₂ h₁)

theorem traceFromStep_compatible_of_lt {Side : Type*} {step : StepRule Side}
    (hstep_compat : StepCompatible step)
    (hcompat_apex_left : ∀ (s : Side) (p₁ _p₂ : ℝ) (t : TrajPath Side),
      t.headSide = s → TrajPath.Compatible (TrajPath.apex s p₁) t)
    (hcompat_apex_right : ∀ (s : Side) (_p₁ p₂ : ℝ) (t : TrajPath Side),
      t.headSide = s → TrajPath.Compatible t (TrajPath.apex s p₂))
    (hcompat_split : ∀ (s : Side) (p₁ p₂ : ℝ) (t₁ t₂ : TrajPath Side),
      p₁ < p₂ → TrajPath.Compatible (TrajPath.step s p₁ false t₁) (TrajPath.step s p₂ true t₂))
    (hcompat_same_dir : ∀ (s : Side) (p₁ p₂ : ℝ) (d : Bool) (t₁ t₂ : TrajPath Side),
      p₁ < p₂ → TrajPath.Compatible t₁ t₂ →
      TrajPath.Compatible (TrajPath.step s p₁ d t₁) (TrajPath.step s p₂ d t₂)) :
    ∀ (fuel : ℕ) (s : Side) {p₁ p₂ : ℝ},
      p₁ < p₂ →
      TrajPath.Compatible (traceFromStep fuel step s p₁) (traceFromStep fuel step s p₂) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s p₁ p₂ _
    exact hcompat_apex_left s p₁ p₂ (TrajPath.apex s p₂) rfl
  | succ n ih =>
    intro s p₁ p₂ hlt
    cases h₁ : step s p₁ with
    | none =>
      rw [traceFromStep_succ_none n step s p₁ h₁]
      exact hcompat_apex_left s p₁ p₂ _ (headSide_traceFromStep (n + 1) step s p₂)
    | some val₁ =>
      rcases val₁ with ⟨s₁', p₁', d₁⟩
      cases h₂ : step s p₂ with
      | none =>
        rw [traceFromStep_succ_none n step s p₂ h₂]
        exact hcompat_apex_right s p₁ p₂ _ (headSide_traceFromStep (n + 1) step s p₁)
      | some val₂ =>
        rcases val₂ with ⟨s₂', p₂', d₂⟩
        rw [traceFromStep_succ_some n step s s₁' p₁ p₁' d₁ h₁,
            traceFromStep_succ_some n step s s₂' p₂ p₂' d₂ h₂]
        cases d₁ <;> cases d₂
        · have hs : s₁' = s₂' := hstep_compat.nextSide_eq h₁ h₂
          subst hs
          exact hcompat_same_dir s p₁ p₂ false _ _ hlt
            (ih s₁' (hstep_compat.nextPos_strictMono hlt h₁ h₂))
        · exact hcompat_split s p₁ p₂ _ _ hlt
        · have hd : false = true := hstep_compat.dir_mono hlt h₁ h₂ rfl
          cases hd
        · have hs : s₁' = s₂' := hstep_compat.nextSide_eq h₁ h₂
          subst hs
          exact hcompat_same_dir s p₁ p₂ true _ _ hlt
            (ih s₁' (hstep_compat.nextPos_strictMono hlt h₁ h₂))

theorem traceFromStep_compatible {Side : Type*} {step : StepRule Side}
    (hstep_compat : StepCompatible step)
    (hcompat_symm : ∀ {t₁ t₂ : TrajPath Side},
      TrajPath.Compatible t₁ t₂ → TrajPath.Compatible t₂ t₁)
    (hcompat_apex_left : ∀ (s : Side) (p₁ _p₂ : ℝ) (t : TrajPath Side),
      t.headSide = s → TrajPath.Compatible (TrajPath.apex s p₁) t)
    (hcompat_apex_right : ∀ (s : Side) (_p₁ p₂ : ℝ) (t : TrajPath Side),
      t.headSide = s → TrajPath.Compatible t (TrajPath.apex s p₂))
    (hcompat_split : ∀ (s : Side) (p₁ p₂ : ℝ) (t₁ t₂ : TrajPath Side),
      p₁ < p₂ → TrajPath.Compatible (TrajPath.step s p₁ false t₁) (TrajPath.step s p₂ true t₂))
    (hcompat_same_dir : ∀ (s : Side) (p₁ p₂ : ℝ) (d : Bool) (t₁ t₂ : TrajPath Side),
      p₁ < p₂ → TrajPath.Compatible t₁ t₂ →
      TrajPath.Compatible (TrajPath.step s p₁ d t₁) (TrajPath.step s p₂ d t₂))
    (fuel : ℕ) (s : Side) {p₁ p₂ : ℝ} (hneq : p₁ ≠ p₂) :
    TrajPath.Compatible (traceFromStep fuel step s p₁) (traceFromStep fuel step s p₂) := by
  rcases lt_trichotomy p₁ p₂ with hlt | heq | hgt
  · exact traceFromStep_compatible_of_lt hstep_compat hcompat_apex_left hcompat_apex_right
      hcompat_split hcompat_same_dir fuel s hlt
  · exact absurd heq hneq
  · exact hcompat_symm (traceFromStep_compatible_of_lt hstep_compat hcompat_apex_left
      hcompat_apex_right hcompat_split hcompat_same_dir fuel s hgt)

structure MeshSideTrajectoryWitness {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (D : Drawing G) (Side α : Type*) [Fintype α] where
  edge : α → Edge G
  pos : α → ℝ
  pos_injective : Function.Injective pos
  leftStartSide : Side
  rightStartSide : Side
  fuelL : ℕ
  fuelR : ℕ
  stepL : StepRule Side
  stepR : StepRule Side
  stepL_compat : StepCompatible stepL
  stepR_compat : StepCompatible stepR
  left_compat : ∀ a b, a ≠ b →
    TrajPath.Compatible
      (traceFromStep fuelL stepL leftStartSide (pos a))
      (traceFromStep fuelL stepL leftStartSide (pos b))
  right_compat : ∀ a b, a ≠ b →
    TrajPath.Compatible
      (traceFromStep fuelR stepR rightStartSide (pos a))
      (traceFromStep fuelR stepR rightStartSide (pos b))
  divergence_crosses_left : ∀ a b, a ≠ b →
    Nonempty (TrajPath.Divergence Side) → D.Crosses (edge a) (edge b)
  divergence_crosses_right : ∀ a b, a ≠ b →
    Nonempty (TrajPath.Divergence Side) → D.Crosses (edge a) (edge b)

def MeshSideTrajectoryWitness.leftPath {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {D : Drawing G} {Side α : Type*} [Fintype α]
    (w : MeshSideTrajectoryWitness D Side α) (a : α) : TrajPath Side :=
  traceFromStep w.fuelL w.stepL w.leftStartSide (w.pos a)

def MeshSideTrajectoryWitness.rightPath {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {D : Drawing G} {Side α : Type*} [Fintype α]
    (w : MeshSideTrajectoryWitness D Side α) (a : α) : TrajPath Side :=
  traceFromStep w.fuelR w.stepR w.rightStartSide (w.pos a)

def mkTwoSidedTrajectorySystem {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {D : Drawing G} {Side α : Type*} [Fintype α]
    (w : MeshSideTrajectoryWitness D Side α)
    (hkey_head : ∀ t₁ t₂ : TrajPath Side, t₁.key = t₂.key → t₁.headPos = t₂.headPos) :
    TwoSidedTrajectorySystem D Side α where
  edge := w.edge
  leftPath := w.leftPath
  rightPath := w.rightPath
  leftKey_injective :=
    traceFromStep_key_injective_of_pos_injective w.fuelL w.stepL w.leftStartSide
      w.pos w.pos_injective hkey_head
  rightKey_injective :=
    traceFromStep_key_injective_of_pos_injective w.fuelR w.stepR w.rightStartSide
      w.pos w.pos_injective hkey_head
  same_left_side := fun _ _ => by simp [MeshSideTrajectoryWitness.leftPath, headSide_traceFromStep]
  same_right_side := fun _ _ => by simp [MeshSideTrajectoryWitness.rightPath, headSide_traceFromStep]
  start_pos_eq := fun _ => by simp [MeshSideTrajectoryWitness.leftPath, MeshSideTrajectoryWitness.rightPath, headPos_traceFromStep]
  start_pos_injective := by
    intro a b hab
    apply w.pos_injective
    simpa [MeshSideTrajectoryWitness.rightPath, headPos_traceFromStep] using hab
  left_compat := w.left_compat
  right_compat := w.right_compat
  divergence_crosses_left := w.divergence_crosses_left
  divergence_crosses_right := w.divergence_crosses_right

def mkOrientedTrajectorySystemFamily {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} {D : Drawing G}
    {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
    (T : GenericTriangleSystem D C F)
    (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (GenericTriangleSystem.meshCuts M)) (Side : Type*)
    [∀ q : GenericTriangleSystem.OrientedMeshSide M, Fintype (T.MeshSideEvent M hsub X q.1 q.2)]
    (w : ∀ q : GenericTriangleSystem.OrientedMeshSide M,
      MeshSideTrajectoryWitness D Side (T.MeshSideEvent M hsub X q.1 q.2))
    (hedge_eq : ∀ (q : GenericTriangleSystem.OrientedMeshSide M) (x : T.MeshSideEvent M hsub X q.1 q.2),
      (w q).edge x = x.1)
    (hkey_head : ∀ t₁ t₂ : TrajPath Side, t₁.key = t₂.key → t₁.headPos = t₂.headPos) :
    T.OrientedTrajectorySystemFamily M hsub X Side where
  trajSystem := fun q => mkTwoSidedTrajectorySystem (w q) hkey_head
  edge_eq := fun q x => hedge_eq q x

def mkOrientedSideSystemFamily {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} {D : Drawing G}
    {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
    (T : GenericTriangleSystem D C F)
    (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (GenericTriangleSystem.meshCuts M)) (Side : Type*)
    [∀ q : GenericTriangleSystem.OrientedMeshSide M, Fintype (T.MeshSideEvent M hsub X q.1 q.2)]
    (w : ∀ q : GenericTriangleSystem.OrientedMeshSide M,
      MeshSideTrajectoryWitness D Side (T.MeshSideEvent M hsub X q.1 q.2))
    (hedge_eq : ∀ (q : GenericTriangleSystem.OrientedMeshSide M) (x : T.MeshSideEvent M hsub X q.1 q.2),
      (w q).edge x = x.1)
    (hkey_head : ∀ t₁ t₂ : TrajPath Side, t₁.key = t₂.key → t₁.headPos = t₂.headPos) :
    T.OrientedSideSystemFamily M hsub X :=
  (mkOrientedTrajectorySystemFamily T M hsub X Side w hedge_eq hkey_head).toOrientedSideSystemFamily

theorem orientation_reversal_preserves_key_order {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {D : Drawing G} {Side α : Type*} [Fintype α]
    (S : TwoSidedTrajectorySystem D Side α)
    (hL : ∀ a b, (S.leftPath a).key < (S.leftPath b).key ↔
      (S.leftPath a).headPos < (S.leftPath b).headPos)
    (hR : ∀ a b, (S.rightPath a).key < (S.rightPath b).key ↔
      (S.rightPath a).headPos < (S.rightPath b).headPos)
    (a b : α) :
    (S.leftPath a).key < (S.leftPath b).key ↔
      (S.rightPath a).key < (S.rightPath b).key := by
  rw [hL, hR, S.start_pos_eq a, S.start_pos_eq b]

theorem left_right_rank_agree_on_same_side {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {D : Drawing G} {Side α : Type*} [Fintype α]
    (S : TwoSidedTrajectorySystem D Side α)
    (hL : ∀ a b, (S.leftPath a).key < (S.leftPath b).key ↔
      (S.leftPath a).headPos < (S.leftPath b).headPos)
    (hR : ∀ a b, (S.rightPath a).key < (S.rightPath b).key ↔
      (S.rightPath a).headPos < (S.rightPath b).headPos)
    (a : α) :
    TwoSidedTrajectorySystem.rankOfKey (fun x => (S.leftPath x).key) a =
      TwoSidedTrajectorySystem.rankOfKey (fun x => (S.rightPath x).key) a := by
  unfold TwoSidedTrajectorySystem.rankOfKey
  congr 1; ext x
  simp [orientation_reversal_preserves_key_order S hL hR]

end PSS.Topology

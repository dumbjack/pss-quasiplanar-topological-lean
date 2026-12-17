module

public import PSS.Topology.MeshSideTrajectoryInstantiation
public import PSS.Topology.TriangleDivergenceUnified

@[expose] public section

namespace PSS.Topology

structure TriangleFaceStepData (Side : Type*) where
  splitPos : ℝ
  leftNextSide : Side
  rightNextSide : Side
  leftMap : ℝ → ℝ
  rightMap : ℝ → ℝ
  leftMap_strictMono : StrictMono leftMap
  rightMap_strictMono : StrictMono rightMap
  active : ℝ → Bool := fun _ => true

noncomputable def mkThresholdStepRule {Side : Type*}
    (data : Side → TriangleFaceStepData Side) : StepRule Side :=
  fun s p =>
    let d := data s
    if d.active p then
      if p < d.splitPos then
        some (d.leftNextSide, d.leftMap p, false)
      else
        some (d.rightNextSide, d.rightMap p, true)
    else
      none

theorem mkThresholdStepRule_eq_some_iff {Side : Type*}
    (data : Side → TriangleFaceStepData Side)
    {s s' : Side} {p p' : ℝ} {dir : Bool} :
    mkThresholdStepRule data s p = some (s', p', dir) ↔
      (data s).active p = true ∧
        ((p < (data s).splitPos ∧
            s' = (data s).leftNextSide ∧ p' = (data s).leftMap p ∧ dir = false) ∨
          ((data s).splitPos ≤ p ∧
            s' = (data s).rightNextSide ∧ p' = (data s).rightMap p ∧ dir = true)) := by
  unfold mkThresholdStepRule
  constructor
  · intro h
    by_cases hact : (data s).active p = true
    · rw [ite_eq_left hact] at h
      by_cases hlt : p < (data s).splitPos
      · rw [ite_eq_left hlt] at h; cases h; exact ⟨hact, Or.inl ⟨hlt, rfl, rfl, rfl⟩⟩
      · rw [ite_eq_right hlt] at h; cases h; exact ⟨hact, Or.inr ⟨le_of_not_gt hlt, rfl, rfl, rfl⟩⟩
    · rw [ite_eq_right hact] at h; cases h
  · rintro ⟨hact, ⟨hlt, rfl, rfl, rfl⟩ | ⟨hge, rfl, rfl, rfl⟩⟩
    · rw [ite_eq_left hact, ite_eq_left hlt]
    · rw [ite_eq_left hact, ite_eq_right (not_lt_of_ge hge)]

theorem mkThresholdStepRule_eq_none_iff {Side : Type*}
    (data : Side → TriangleFaceStepData Side) {s : Side} {p : ℝ} :
    mkThresholdStepRule data s p = none ↔ (data s).active p = false := by
  unfold mkThresholdStepRule
  by_cases hact : (data s).active p = true
  · by_cases hlt : p < (data s).splitPos <;> simp [hact, hlt]
  · have hf : (data s).active p = false := by
      cases h : (data s).active p
      · rfl
      · exact absurd h hact
    simp [hf]

theorem mkThresholdStepRule_active_of_some {Side : Type*}
    (data : Side → TriangleFaceStepData Side)
    {s s' : Side} {p p' : ℝ} {dir : Bool}
    (h : mkThresholdStepRule data s p = some (s', p', dir)) :
    (data s).active p = true :=
  ((mkThresholdStepRule_eq_some_iff data).mp h).1

theorem mkThresholdStepRule_dir_false_lt_split {Side : Type*}
    (data : Side → TriangleFaceStepData Side)
    {s s' : Side} {p p' : ℝ}
    (h : mkThresholdStepRule data s p = some (s', p', false)) :
    p < (data s).splitPos := by
  rcases ((mkThresholdStepRule_eq_some_iff data).mp h).2 with ⟨hlt, _, _, _⟩ | ⟨_, _, _, hd⟩
  · exact hlt
  · cases hd

theorem mkThresholdStepRule_dir_true_ge_split {Side : Type*}
    (data : Side → TriangleFaceStepData Side)
    {s s' : Side} {p p' : ℝ}
    (h : mkThresholdStepRule data s p = some (s', p', true)) :
    (data s).splitPos ≤ p := by
  rcases ((mkThresholdStepRule_eq_some_iff data).mp h).2 with ⟨_, _, _, hd⟩ | ⟨hge, _, _, _⟩
  · cases hd
  · exact hge

theorem mkThresholdStepRule_lt_of_dir_false_true {Side : Type*}
    (data : Side → TriangleFaceStepData Side)
    {s s₁' s₂' : Side} {p₁ p₂ p₁' p₂' : ℝ}
    (h₁ : mkThresholdStepRule data s p₁ = some (s₁', p₁', false))
    (h₂ : mkThresholdStepRule data s p₂ = some (s₂', p₂', true)) :
    p₁ < p₂ :=
  lt_of_lt_of_le
    (mkThresholdStepRule_dir_false_lt_split data h₁)
    (mkThresholdStepRule_dir_true_ge_split data h₂)

theorem mkThresholdStepRule_stepCompatible {Side : Type*}
    (data : Side → TriangleFaceStepData Side) :
    StepCompatible (mkThresholdStepRule data) where
  dir_mono := by
    intro s p₁ p₂ s₁' s₂' p₁' p₂' d₁ d₂ hlt h₁ h₂ hd₁
    subst hd₁
    have hge₁ := mkThresholdStepRule_dir_true_ge_split data h₁
    have hge₂ : (data s).splitPos ≤ p₂ := le_trans hge₁ (le_of_lt hlt)
    rcases ((mkThresholdStepRule_eq_some_iff data).mp h₂).2 with ⟨h2lt, _, _, _⟩ | ⟨_, _, _, hd₂⟩
    · exact absurd h2lt (not_lt_of_ge hge₂)
    · exact hd₂
  nextSide_eq := by
    intro s p₁ p₂ s₁' s₂' p₁' p₂' d h₁ h₂
    cases d with
    | false =>
      rcases ((mkThresholdStepRule_eq_some_iff data).mp h₁).2 with ⟨_, hs₁, _, _⟩ | ⟨_, _, _, hd₁⟩
      · rcases ((mkThresholdStepRule_eq_some_iff data).mp h₂).2 with ⟨_, hs₂, _, _⟩ | ⟨_, _, _, hd₂⟩
        · exact hs₁.trans hs₂.symm
        · cases hd₂
      · cases hd₁
    | true =>
      rcases ((mkThresholdStepRule_eq_some_iff data).mp h₁).2 with ⟨_, _, _, hd₁⟩ | ⟨_, hs₁, _, _⟩
      · cases hd₁
      · rcases ((mkThresholdStepRule_eq_some_iff data).mp h₂).2 with ⟨_, _, _, hd₂⟩ | ⟨_, hs₂, _, _⟩
        · cases hd₂
        · exact hs₁.trans hs₂.symm
  nextPos_strictMono := by
    intro s p₁ p₂ s' p₁' p₂' d hlt h₁ h₂
    cases d with
    | false =>
      rcases ((mkThresholdStepRule_eq_some_iff data).mp h₁).2 with ⟨_, _, hp₁, _⟩ | ⟨_, _, _, hd₁⟩
      · rcases ((mkThresholdStepRule_eq_some_iff data).mp h₂).2 with ⟨_, _, hp₂, _⟩ | ⟨_, _, _, hd₂⟩
        · rw [hp₁, hp₂]; exact (data s).leftMap_strictMono hlt
        · cases hd₂
      · cases hd₁
    | true =>
      rcases ((mkThresholdStepRule_eq_some_iff data).mp h₁).2 with ⟨_, _, _, hd₁⟩ | ⟨_, _, hp₁, _⟩
      · cases hd₁
      · rcases ((mkThresholdStepRule_eq_some_iff data).mp h₂).2 with ⟨_, _, _, hd₂⟩ | ⟨_, _, hp₂, _⟩
        · cases hd₂
        · rw [hp₁, hp₂]; exact (data s).rightMap_strictMono hlt

theorem mkThresholdStepRule_nextPos_injective {Side : Type*}
    (data : Side → TriangleFaceStepData Side)
    {s s' : Side} {p₁ p₂ p' : ℝ} {d : Bool}
    (h₁ : mkThresholdStepRule data s p₁ = some (s', p', d))
    (h₂ : mkThresholdStepRule data s p₂ = some (s', p', d)) :
    p₁ = p₂ := by
  have hcompat := mkThresholdStepRule_stepCompatible data
  rcases lt_trichotomy p₁ p₂ with hlt | heq | hgt
  · exact absurd (hcompat.nextPos_strictMono hlt h₁ h₂) (lt_irrefl p')
  · exact heq
  · exact absurd (hcompat.nextPos_strictMono hgt h₂ h₁) (lt_irrefl p')

theorem mkThresholdStepRule_nextPos_lt_iff {Side : Type*}
    (data : Side → TriangleFaceStepData Side)
    {s s' : Side} {p₁ p₂ p₁' p₂' : ℝ} {d : Bool}
    (h₁ : mkThresholdStepRule data s p₁ = some (s', p₁', d))
    (h₂ : mkThresholdStepRule data s p₂ = some (s', p₂', d)) :
    p₁' < p₂' ↔ p₁ < p₂ := by
  have hcompat := mkThresholdStepRule_stepCompatible data
  constructor
  · intro hlt'
    rcases lt_trichotomy p₁ p₂ with hlt | heq | hgt
    · exact hlt
    · subst heq; rw [h₁] at h₂; cases h₂; exact absurd hlt' (lt_irrefl p₁')
    · exact absurd (lt_trans hlt' (hcompat.nextPos_strictMono hgt h₂ h₁)) (lt_irrefl p₁')
  · intro hlt; exact hcompat.nextPos_strictMono hlt h₁ h₂

inductive TerminatesWithin {Side : Type*} (step : StepRule Side) :
    ℕ → Side → ℝ → Prop
  | none (n : ℕ) (s : Side) (p : ℝ) (h : step s p = none) :
      TerminatesWithin step (n + 1) s p
  | succ (n : ℕ) (s s' : Side) (p p' : ℝ) (d : Bool)
      (h : step s p = some (s', p', d))
      (hrec : TerminatesWithin step n s' p') :
      TerminatesWithin step (n + 1) s p

theorem TerminatesWithin.mono {Side : Type*} {step : StepRule Side}
    {m n : ℕ} {s : Side} {p : ℝ}
    (ht : TerminatesWithin step m s p) (hmn : m ≤ n) :
    TerminatesWithin step n s p := by
  induction ht generalizing n with
  | none _ s p h =>
    cases n with
    | zero => omega
    | succ n' => exact TerminatesWithin.none n' s p h
  | succ _ s s' p p' d h _ ih =>
    cases n with
    | zero => omega
    | succ n' => exact TerminatesWithin.succ n' s s' p p' d h (ih (by omega))

theorem traceFromStep_eq_of_le_fuel {Side : Type*}
    {step : StepRule Side} {m n : ℕ} {s : Side} {p : ℝ}
    (ht : TerminatesWithin step m s p) (hmn : m ≤ n) :
    traceFromStep m step s p = traceFromStep n step s p := by
  induction ht generalizing n with
  | none _ s p h =>
    cases n with
    | zero => omega
    | succ n' => simp [traceFromStep, h]
  | succ _ s s' p p' d h _ ih =>
    cases n with
    | zero => omega
    | succ n' => simp [traceFromStep, h, ih (Nat.le_of_succ_le_succ hmn)]

def dirBoolToExitKind : Bool → TriangleExitKind
  | false => 0  -- AC
  | true => 2   -- BC

theorem dirBoolToExitKind_injective : Function.Injective dirBoolToExitKind := by
  intro a b h; cases a <;> cases b <;> simp [dirBoolToExitKind] at h ⊢

theorem isCrossingExitPair_false_true_eq :
    isCrossingExitPair (dirBoolToExitKind true) (dirBoolToExitKind false) = true := rfl

theorem threshold_split_opposite_dirs {Side : Type*}
    (data : Side → TriangleFaceStepData Side)
    {s s₁' s₂' : Side} {p₁ p₂ p₁' p₂' : ℝ}
    (h₁ : mkThresholdStepRule data s p₁ = some (s₁', p₁', false))
    (h₂ : mkThresholdStepRule data s p₂ = some (s₂', p₂', true)) :
    p₁ < p₂ ∧ isCrossingExitPair (dirBoolToExitKind true) (dirBoolToExitKind false) = true :=
  ⟨mkThresholdStepRule_lt_of_dir_false_true data h₁ h₂, rfl⟩

structure ThresholdTrajectoryBundle {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (D : Drawing G) (Side α : Type*) [Fintype α] where
  edge : α → Edge G
  pos : α → ℝ
  pos_injective : Function.Injective pos
  leftStartSide : Side
  rightStartSide : Side
  fuelL : ℕ
  fuelR : ℕ
  leftRule : Side → TriangleFaceStepData Side
  rightRule : Side → TriangleFaceStepData Side
  left_compat : ∀ a b, a ≠ b →
    TrajPath.Compatible
      (traceFromStep fuelL (mkThresholdStepRule leftRule) leftStartSide (pos a))
      (traceFromStep fuelL (mkThresholdStepRule leftRule) leftStartSide (pos b))
  right_compat : ∀ a b, a ≠ b →
    TrajPath.Compatible
      (traceFromStep fuelR (mkThresholdStepRule rightRule) rightStartSide (pos a))
      (traceFromStep fuelR (mkThresholdStepRule rightRule) rightStartSide (pos b))
  divergence_crosses_left : ∀ a b, a ≠ b →
    Nonempty (TrajPath.Divergence Side) → D.Crosses (edge a) (edge b)
  divergence_crosses_right : ∀ a b, a ≠ b →
    Nonempty (TrajPath.Divergence Side) → D.Crosses (edge a) (edge b)

noncomputable def ThresholdTrajectoryBundle.toMeshSideTrajectoryWitness
    {V : Type*} [LinearOrder V] {G : SimpleGraph V} {D : Drawing G}
    {Side α : Type*} [Fintype α]
    (b : ThresholdTrajectoryBundle D Side α) :
    MeshSideTrajectoryWitness D Side α where
  edge := b.edge
  pos := b.pos
  pos_injective := b.pos_injective
  leftStartSide := b.leftStartSide
  rightStartSide := b.rightStartSide
  fuelL := b.fuelL
  fuelR := b.fuelR
  stepL := mkThresholdStepRule b.leftRule
  stepR := mkThresholdStepRule b.rightRule
  stepL_compat := mkThresholdStepRule_stepCompatible b.leftRule
  stepR_compat := mkThresholdStepRule_stepCompatible b.rightRule
  left_compat := b.left_compat
  right_compat := b.right_compat
  divergence_crosses_left := b.divergence_crosses_left
  divergence_crosses_right := b.divergence_crosses_right

noncomputable def ThresholdTrajectoryBundle.toTwoSidedTrajectorySystem
    {V : Type*} [LinearOrder V] {G : SimpleGraph V} {D : Drawing G}
    {Side α : Type*} [Fintype α]
    (b : ThresholdTrajectoryBundle D Side α)
    (hkey_head : ∀ t₁ t₂ : TrajPath Side, t₁.key = t₂.key → t₁.headPos = t₂.headPos) :
    TwoSidedTrajectorySystem D Side α :=
  mkTwoSidedTrajectorySystem b.toMeshSideTrajectoryWitness hkey_head

end PSS.Topology

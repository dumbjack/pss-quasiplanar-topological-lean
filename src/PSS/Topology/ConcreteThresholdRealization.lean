module

public import PSS.Topology.GenericTrajectoryGlue
public import PSS.Topology.ConcreteTrajectoryStep

@[expose] public section

namespace PSS.Topology

section ConcreteTriangleSteps

/-- Identity triangle-face step: keeps the position coordinate unchanged on both branches. -/
def TriangleFaceStepData.idStep {Side : Type*}
    (splitPos : ℝ) (leftSide rightSide : Side) : TriangleFaceStepData Side where
  splitPos := splitPos
  leftNextSide := leftSide
  rightNextSide := rightSide
  leftMap := id
  rightMap := id
  leftMap_strictMono := strictMono_id
  rightMap_strictMono := strictMono_id
  active := fun _ => true

/-- Affine triangle-face step: applies strictly increasing affine maps on both branches. -/
def TriangleFaceStepData.affineStep {Side : Type*}
    (splitPos aL bL aR bR : ℝ) (haL : 0 < aL) (haR : 0 < aR)
    (leftSide rightSide : Side) : TriangleFaceStepData Side where
  splitPos := splitPos
  leftNextSide := leftSide
  rightNextSide := rightSide
  leftMap := fun p => aL * p + bL
  rightMap := fun p => aR * p + bR
  leftMap_strictMono := by
    intro x y hxy
    have hmul : aL * x < aL * y := mul_lt_mul_of_pos_left hxy haL
    linarith
  rightMap_strictMono := by
    intro x y hxy
    have hmul : aR * x < aR * y := mul_lt_mul_of_pos_left hxy haR
    linarith
  active := fun _ => true

/-- Terminal triangle-face step: inactive at every position coordinate. -/
def TriangleFaceStepData.terminalStep {Side : Type*}
    (splitPos : ℝ) (defaultSide : Side) : TriangleFaceStepData Side where
  splitPos := splitPos
  leftNextSide := defaultSide
  rightNextSide := defaultSide
  leftMap := id
  rightMap := id
  leftMap_strictMono := strictMono_id
  rightMap_strictMono := strictMono_id
  active := fun _ => false

theorem affineStep_leftMap_strictMono {Side : Type*}
    (splitPos aL bL aR bR : ℝ) (haL : 0 < aL) (haR : 0 < aR)
    (leftSide rightSide : Side) :
    StrictMono
      (TriangleFaceStepData.affineStep splitPos aL bL aR bR haL haR leftSide rightSide).leftMap :=
  (TriangleFaceStepData.affineStep splitPos aL bL aR bR haL haR leftSide rightSide).leftMap_strictMono

theorem affineStep_rightMap_strictMono {Side : Type*}
    (splitPos aL bL aR bR : ℝ) (haL : 0 < aL) (haR : 0 < aR)
    (leftSide rightSide : Side) :
    StrictMono
      (TriangleFaceStepData.affineStep splitPos aL bL aR bR haL haR leftSide rightSide).rightMap :=
  (TriangleFaceStepData.affineStep splitPos aL bL aR bR haL haR leftSide rightSide).rightMap_strictMono

theorem affineStep_preserves_lt {Side : Type*}
    (splitPos aL bL aR bR : ℝ) (haL : 0 < aL) (haR : 0 < aR)
    (leftSide rightSide : Side) {p₁ p₂ : ℝ} (hp : p₁ < p₂) :
    let d := TriangleFaceStepData.affineStep splitPos aL bL aR bR haL haR leftSide rightSide
    d.leftMap p₁ < d.leftMap p₂ ∧ d.rightMap p₁ < d.rightMap p₂ := by
  dsimp
  exact ⟨affineStep_leftMap_strictMono splitPos aL bL aR bR haL haR leftSide rightSide hp,
         affineStep_rightMap_strictMono splitPos aL bL aR bR haL haR leftSide rightSide hp⟩

end ConcreteTriangleSteps

section TerminalAndRankTermination

theorem mkThresholdStepRule_terminal_eq_none {Side : Type*}
    (data : Side → TriangleFaceStepData Side) (s : Side) (p : ℝ)
    (hterm : (data s).active p = false) :
    mkThresholdStepRule data s p = none :=
  (mkThresholdStepRule_eq_none_iff data).mpr hterm

theorem TerminatesWithin_one_of_terminal {Side : Type*}
    (data : Side → TriangleFaceStepData Side) (s : Side) (p : ℝ)
    (hterm : (data s).active p = false) :
    TerminatesWithin (mkThresholdStepRule data) 1 s p :=
  TerminatesWithin.none 0 s p (mkThresholdStepRule_terminal_eq_none data s p hterm)

theorem TerminatesWithin_of_rank_decrease {Side : Type*}
    (step : StepRule Side) (rank : Side → ℕ)
    (hdec : ∀ s p s' p' d, step s p = some (s', p', d) → rank s' < rank s) :
    ∀ s p, TerminatesWithin step (rank s + 1) s p := by
  intro s
  induction h : rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    intro p
    cases hstep : step s p with
    | none =>
      exact TerminatesWithin.none k s p hstep
    | some r =>
      rcases r with ⟨s', p', d⟩
      have hlt : rank s' < k := h ▸ hdec s p s' p' d hstep
      have hterm' : TerminatesWithin step (rank s' + 1) s' p' :=
        ih (rank s') hlt s' rfl p'
      exact TerminatesWithin.succ k s s' p p' d hstep (hterm'.mono (by omega))

theorem traceFromStep_stable_of_rank_decrease {Side : Type*}
    (step : StepRule Side) (rank : Side → ℕ)
    (hdec : ∀ s p s' p' d, step s p = some (s', p', d) → rank s' < rank s)
    (s : Side) (p : ℝ) {fuel : ℕ} (hfuel : rank s + 1 ≤ fuel) :
    traceFromStep (rank s + 1) step s p = traceFromStep fuel step s p :=
  traceFromStep_eq_of_le_fuel
    (TerminatesWithin_of_rank_decrease step rank hdec s p) hfuel

end TerminalAndRankTermination

section SideReversalAndSplits

/-- Construct `SideReversalData` from an involutive equivalence negating position
and preserving edge labels. -/
def SideReversalData.of_neg_equiv {α E : Type*}
    (equiv : α ≃ α) (hinvol : Function.Involutive equiv)
    (pos : α → ℝ) (edge : α → E)
    (hpos : ∀ x, pos (equiv x) = -pos x)
    (hedge : ∀ x, edge (equiv x) = edge x) :
    SideReversalData α (E := E) where
  equiv := equiv
  involutive := Equiv.ext fun x => by simpa using hinvol x
  pos := pos
  edge := edge
  pos_equiv := hpos
  edge_equiv := hedge

theorem oppositeBranchSplit_irrefl {α : Type*}
    (pos : α → ℝ) (branch : α → Bool) (a : α) :
    ¬ IsOppositeBranchSplit pos branch a a := by
  intro h
  exact h.1 rfl

theorem oppositeBranchSplit_asymm_pos {α : Type*}
    (pos : α → ℝ) (branch : α → Bool) {a b : α} :
    IsOppositeBranchSplit pos branch a b → ¬ IsOppositeBranchSplit pos branch b a := by
  intro h₁ h₂
  exact lt_asymm h₁.2.1 h₂.2.1

theorem oppositeBranchSplit_ne_of_eq_true_false {α : Type*}
    (pos : α → ℝ) (branch : α → Bool) {a b : α}
    (hne : a ≠ b) (hpos : pos a < pos b) (ha : branch a = true) (hb : branch b = false) :
    IsOppositeBranchSplit pos branch a b :=
  threshold_pair_crossing_of_strict_order pos branch hne hpos ha hb

theorem exists_split_in_nonempty_ordered_pair {α : Type*}
    (pos : α → ℝ) (branch : α → Bool) {a b : α}
    (hpos : pos a < pos b) (hne : branch a ≠ branch b) :
    IsOppositeBranchSplit pos branch a b ∨ IsOppositeBranchSplit pos branch b a := by
  refine Or.inl ⟨?_, hpos, hne⟩
  intro h
  subst h
  exact lt_irrefl (pos a) hpos

end SideReversalAndSplits

section ActiveStepDirection

theorem step_eq_some_of_active_true {Side : Type*}
    (data : Side → TriangleFaceStepData Side) (s : Side) (p : ℝ)
    (hact : (data s).active p = true) :
    ∃ s' p' d, mkThresholdStepRule data s p = some (s', p', d) := by
  by_cases hlt : p < (data s).splitPos
  · refine ⟨(data s).leftNextSide, (data s).leftMap p, false, ?_⟩
    exact (mkThresholdStepRule_eq_some_iff data).mpr ⟨hact, Or.inl ⟨hlt, rfl, rfl, rfl⟩⟩
  · refine ⟨(data s).rightNextSide, (data s).rightMap p, true, ?_⟩
    exact (mkThresholdStepRule_eq_some_iff data).mpr
      ⟨hact, Or.inr ⟨le_of_not_gt hlt, rfl, rfl, rfl⟩⟩

theorem step_dir_determined_by_split {Side : Type*}
    (data : Side → TriangleFaceStepData Side) (s : Side) (p : ℝ)
    (s' : Side) (p' : ℝ) (dir : Bool)
    (_hact : (data s).active p = true)
    (hstep : mkThresholdStepRule data s p = some (s', p', dir)) :
    dir = false ↔ p < (data s).splitPos := by
  rcases ((mkThresholdStepRule_eq_some_iff data).mp hstep).2 with
    ⟨hlt, _, _, hd⟩ | ⟨hge, _, _, hd⟩
  · simp [hlt, hd]
  · simp [not_lt_of_ge hge, hd]

end ActiveStepDirection

end PSS.Topology

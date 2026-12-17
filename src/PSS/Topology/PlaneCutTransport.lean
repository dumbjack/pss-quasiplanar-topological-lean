module

public import PSS.Topology.CutGermPreservation

@[expose] public section
noncomputable section
namespace PSS.Topology
variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}

def Arc.mapPlane (a : Arc) (φ : Point ≃ₜ Point) : Arc where
  toFun := φ ∘ a.toFun
  continuous_toFun := φ.continuous.comp a.continuous_toFun
  injective_on_unit := fun _ hs _ ht h => a.injective_on_unit hs ht (φ.injective h)

def Drawing.mapPlane (D : Drawing G) (φ : Point ≃ₜ Point) : Drawing G where
  vertexPoint := φ ∘ D.vertexPoint
  vertexPoint_injective := φ.injective.comp D.vertexPoint_injective
  curve := fun e => (D.curve e).mapPlane φ
  curve_start := by intro e; change φ ((D.curve e).start) = φ (D.vertexPoint e.source); rw [D.curve_start]
  curve_finish := by intro e; change φ ((D.curve e).finish) = φ (D.vertexPoint e.target); rw [D.curve_finish]
  no_unrelated_vertex := by
    intro e v hs ht t hi he
    exact D.no_unrelated_vertex e v hs ht t hi (φ.injective he)

@[simp] theorem Drawing.mapPlane_vertex (D : Drawing G) (φ : Point ≃ₜ Point) (v : V) :
    (D.mapPlane φ).vertexPoint v = φ (D.vertexPoint v) := rfl

@[simp] theorem Drawing.mapPlane_curve (D : Drawing G) (φ : Point ≃ₜ Point) (e : Edge G) (t : ℝ) :
    ((D.mapPlane φ).curve e).toFun t = φ ((D.curve e).toFun t) := rfl

theorem Drawing.mapPlane_crosses (D : Drawing G) (φ : Point ≃ₜ Point) (e f : Edge G) :
    (D.mapPlane φ).Crosses e f ↔ D.Crosses e f := by
  constructor
  · rintro ⟨hne,s,t,hs,ht,he⟩
    exact ⟨hne,s,t,hs,ht,φ.injective he⟩
  · rintro ⟨hne,s,t,hs,ht,he⟩
    exact ⟨hne,s,t,hs,ht,congrArg φ he⟩

theorem Arc.mapPlane_cutHitParams (a : Arc) (φ : Point ≃ₜ Point) (K : Set Point) :
    (a.mapPlane φ).cutHitParams (φ '' K) = a.cutHitParams K := by
  ext t
  change (IsInteriorParam t ∧ φ (a.toFun t) ∈ φ '' K) ↔ (IsInteriorParam t ∧ a.toFun t ∈ K)
  constructor
  · rintro ⟨ht,x,hx,he⟩
    exact ⟨ht,φ.injective he ▸ hx⟩
  · rintro ⟨ht,hx⟩
    exact ⟨ht,a.toFun t,hx,rfl⟩

theorem Drawing.mapPlane_cutHitParams (D : Drawing G) (φ : Point ≃ₜ Point)
    (K : Set Point) (e : Edge G) :
    ((D.mapPlane φ).curve e).cutHitParams (φ '' K) = (D.curve e).cutHitParams K :=
  (D.curve e).mapPlane_cutHitParams φ K

theorem Drawing.mapPlane_mapPlane_symm (D : Drawing G) (φ : Point ≃ₜ Point) :
    (D.mapPlane φ).mapPlane φ.symm = D := by
  cases D
  simp [Drawing.mapPlane,Arc.mapPlane,Function.comp_def]

theorem Drawing.mapPlane_germs {D' D : Drawing G} {K : Set Point}
    (φ : Point ≃ₜ Point) (hg : D'.CutGermSubset D K) :
    (D'.mapPlane φ).CutGermSubset (D.mapPlane φ) (φ '' K) := by
  intro e t ht
  rw [D'.mapPlane_cutHitParams φ K e] at ht
  obtain ⟨ε,hε,he⟩ := hg e t ht
  exact ⟨ε,hε,fun s hs => congrArg φ (he s hs)⟩

theorem plane_image_symm_image (φ : Point ≃ₜ Point) (K : Set Point) :
    φ.symm '' (φ '' K) = K := by
  ext x
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,he⟩
    rw [← he,φ.symm_apply_apply]
    exact hz
  · intro hx
    exact ⟨φ x,⟨x,hx,rfl⟩,φ.symm_apply_apply x⟩

def FiniteCutDrawing.mapPlane [Fintype V] {K : Set Point}
    (D : FiniteCutDrawing G K) (φ : Point ≃ₜ Point) :
    FiniteCutDrawing G (φ '' K) :=
  ⟨D.val.mapPlane φ,fun e => by rw [D.val.mapPlane_cutHitParams φ K e]; exact D.property e⟩

theorem FiniteCutDrawing.cost_mapPlane [Fintype V] {K : Set Point}
    (D : FiniteCutDrawing G K) (φ : Point ≃ₜ Point) :
    (D.mapPlane φ).cost = D.cost := by
  unfold FiniteCutDrawing.cost
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  ext t
  simp only [Set.Finite.mem_toFinset]
  exact Set.ext_iff.mp (D.val.mapPlane_cutHitParams φ K e) t


/-- Simultaneous return elimination in arbitrary global plane charts.
Each chart is allowed to differ; the minimization is always in the
original drawing, with the same global finite cut count. -/
theorem no_chart_returns_at_cut_minimum [Fintype V]
    (D : Drawing G) (K : Set Point)
    (hf : ∀ e, ((D.curve e).cutHitParams K).Finite)
    (P : Type*) (φ : P → Point ≃ₜ Point)
    (a b c h : P → ℝ) (B : P → Set Point)
    (hh : ∀ i, 0 < h i)
    (hB : ∀ i, IsClosed (B i))
    (hK : ∀ i, φ i '' K = horizontalBase (a i) (b i) ∪ B i)
    (hBside : ∀ i, ∀ z ∈ horizontalBase (a i) (b i),
      a i < z.1 → z.1 < b i → z ∉ B i)
    (hend : ∀ i, ∀ e : Edge G, ∀ t : ℝ, IsInteriorParam t →
      ((D.mapPlane (φ i)).curve e).toFun t ∈ horizontalBase (a i) (b i) →
      a i < (((D.mapPlane (φ i)).curve e).toFun t).1 ∧
      (((D.mapPlane (φ i)).curve e).toFun t).1 < b i)
    (hvside : ∀ i v, (D.mapPlane (φ i)).vertexPoint v ∉ horizontalBase (a i) (b i))
    (hvT : ∀ i v, (D.mapPlane (φ i)).vertexPoint v ∉ horizontalTriangle (a i) (b i) (c i) (h i))
    (htrans : ∀ i, (D.mapPlane (φ i)).StrongHorizontalTransverse (a i) (b i)) :
    ∃ X : FiniteCutDrawing G K,
      X.val.vertexPoint = D.vertexPoint ∧
      (∀ e f, X.val.Crosses e f → D.Crosses e f) ∧
      X.val.CutGermSubset D K ∧
      ∀ i, IsEmpty (SideReturn (X.val.mapPlane (φ i)) (horizontalBase (a i) (b i))
        (horizontalTriangle (a i) (b i) (c i) (h i))) := by
  obtain ⟨X,hv,hc,hg,hmin⟩ := exists_cut_minimum D K hf
  refine ⟨X,hv,hc,hg,?_⟩
  intro i
  constructor
  intro R
  let F := φ i
  let W := X.mapPlane F
  have hs : horizontalBase (a i) (b i) ⊆ F '' K := fun z hz => (hK i).symm ▸ Or.inl hz
  have hgc : W.val.CutGermSubset (D.mapPlane F) (F '' K) := Drawing.mapPlane_germs F hg
  have hvc : W.val.vertexPoint = (D.mapPlane F).vertexPoint := by
    funext v
    change F (X.val.vertexPoint v) = F (D.vertexPoint v)
    rw [hv]
  have hend' (e : Edge G) (t : ℝ) (hi : IsInteriorParam t)
      (ht : (W.val.curve e).toFun t ∈ horizontalBase (a i) (b i)) :
      a i < ((W.val.curve e).toFun t).1 ∧ ((W.val.curve e).toFun t).1 < b i := by
    obtain ⟨ε,hε,he⟩ := hgc e t ⟨hi,hs ht⟩
    have heq := he t ⟨by linarith,by linarith⟩
    rw [heq]
    exact hend i e t hi (heq ▸ ht)
  obtain ⟨Y,hy,hcross,hgerm,hfY,hdec⟩ :=
    SideReturn.horizontal_return_improvement_germs W.val (hh i) hend'
      (by intro v; rw [hvc]; exact hvside i v)
      (by intro v; rw [hvc]; exact hvT i v)
      (Drawing.transverse_preserved_of_cutGermSubset hgc _ _ hs (htrans i))
      (F '' K) (B i) (hB i) (hK i) (hBside i) W.property ⟨R⟩
  let ZD := Y.mapPlane F.symm
  have hzSet (e : Edge G) :
      (ZD.curve e).cutHitParams K = (Y.curve e).cutHitParams (F '' K) := by
    have he := Y.mapPlane_cutHitParams F.symm (F '' K) e
    rw [plane_image_symm_image] at he
    exact he
  have hfZ (e : Edge G) : ((ZD.curve e).cutHitParams K).Finite := by
    rw [hzSet e]; exact hfY e
  let Z : FiniteCutDrawing G K := ⟨ZD,hfZ⟩
  have hzV : Z.val.vertexPoint = X.val.vertexPoint := by
    funext v
    change F.symm (Y.vertexPoint v) = X.val.vertexPoint v
    rw [hy]
    exact F.symm_apply_apply _
  have hzC (e f : Edge G) (ht : Z.val.Crosses e f) : X.val.Crosses e f :=
    (X.val.mapPlane_crosses F e f).mp (hcross e f ((Y.mapPlane_crosses F.symm e f).mp ht))
  have hzG : Z.val.CutGermSubset X.val K := by
    have he := Drawing.mapPlane_germs F.symm hgerm
    change ZD.CutGermSubset ((X.val.mapPlane F).mapPlane F.symm) (F.symm '' (F '' K)) at he
    rw [plane_image_symm_image,Drawing.mapPlane_mapPlane_symm] at he
    exact he
  have hcost : Z.cost = ∑ e : Edge G, (hfY e).toFinset.card := by
    unfold FiniteCutDrawing.cost
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    ext t
    simp only [Set.Finite.mem_toFinset]
    exact Set.ext_iff.mp (hzSet e) t
  have hcostW : W.cost = X.cost := X.cost_mapPlane F
  have hless : Z.cost < X.cost := by
    rw [hcost,← hcostW]
    exact hdec
  exact (not_lt_of_ge (hmin Z (hzV.trans hv) (fun e f hh => hc e f (hzC e f hh))
    (Drawing.cutGermSubset_trans hzG hg))) hless

end PSS.Topology

module

public import PSS.Topology.SimultaneousCoreClearance

@[expose] public section
open unitInterval
noncomputable section
namespace PSS.Topology

theorem PolygonalIn.mono {S U : Set Point} {x y : Point} {n : ℕ}
    (h : PolygonalIn S x y n) (hs : S ⊆ U) : PolygonalIn U x y n := by
  induction h with
  | refl hx => exact .refl _ (hs hx)
  | step h hh ih => exact .step ih (hh.trans hs)

def Arc.ofSimplePath {x y : Point} (γ : Path x y) (h : Function.Injective γ) : Arc where
  toFun := γ.extend
  continuous_toFun := γ.continuous_extend
  injective_on_unit := by
    intro s hs t ht he
    rw [γ.extend_apply hs,γ.extend_apply ht] at he
    exact congrArg Subtype.val (h he)

theorem Arc.ofSimplePath_start {x y : Point} (γ : Path x y) (h : Function.Injective γ) :
    (Arc.ofSimplePath γ h).start = x := γ.extend_zero

theorem Arc.ofSimplePath_finish {x y : Point} (γ : Path x y) (h : Function.Injective γ) :
    (Arc.ofSimplePath γ h).finish = y := γ.extend_one

theorem Arc.ofSimplePath_closedTrace {x y : Point} (γ : Path x y) (h : Function.Injective γ) :
    (Arc.ofSimplePath γ h).closedTrace = Set.range γ := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,(γ.extend_apply ht).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t.val,t.property,γ.extend_apply t.property⟩

/-- A simple arc has polygonal trace if its image is a finite union
of consecutive straight segments. No parameter-speed restriction. -/
def Arc.IsPolygonal (a : Arc) : Prop :=
  ∃ (n : ℕ) (f : ℕ → Point), a.closedTrace = indexedChainTrace f n

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G}
namespace BallTrimSystem

def trimInterval (T : BallTrimSystem D) (e : Edge G) : ArcInterval :=
  ⟨T.lo e,T.hi e,(T.lo_pos e).le,(T.lo_half e).trans (T.hi_half e),(T.hi_lt_one e).le⟩

theorem core_eq_trimmed_trace (T : BallTrimSystem D) (e : Edge G) :
    ((D.curve e).restrictInterval (T.trimInterval e)).closedTrace = T.core e := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨(T.trimInterval e).param t,(T.trimInterval e).param_mem_interval ht,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨s,hs,he⟩ := (T.trimInterval e).param_surjOn ht
    exact ⟨s,hs,by change (D.curve e).toFun ((T.trimInterval e).param s) = _; rw [he]⟩

theorem exists_allowed_polygonal_walk (T : BallTrimSystem D) (d : Edge G → ℝ)
    (hd : ∀ e, 0 < d e) (e : Edge G) :
    ∃ n, PolygonalIn (T.allowedRegion d e) (D.vertexPoint e.source) (D.vertexPoint e.target) n := by
  let a := (D.curve e).restrictInterval (T.trimInterval e)
  obtain ⟨n,hw⟩ := exists_polygonal_walk_in_tube a.toFun a.continuous_toFun (d e/2)
    (by linarith [hd e])
  have htrace : a.toFun '' Set.Icc (0:ℝ) 1 = T.core e := T.core_eq_trimmed_trace e
  rw [htrace] at hw
  have hA : a.toFun 0 = T.port e false := Arc.restrictInterval_start _ _
  have hB : a.toFun 1 = T.port e true := Arc.restrictInterval_finish _ _
  have hw' : PolygonalIn (T.allowedRegion d e) (T.port e false) (T.port e true) n := by
    rw [hA,hB] at hw
    exact hw.mono (fun _ h => Or.inl h)
  have hs : closedSegment (D.vertexPoint e.source) (T.port e false) ⊆ T.allowedRegion d e :=
    fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨false,h⟩)
  have ht : closedSegment (T.port e true) (D.vertexPoint e.target) ⊆ T.allowedRegion d e := by
    rw [closedSegment_eq_segment,segment_symm,← closedSegment_eq_segment]
    exact fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨true,h⟩)
  have hstart := hs (closedSegment_left _ _)
  have hprefix : PolygonalIn (T.allowedRegion d e) (D.vertexPoint e.source) (T.port e false) 1 :=
    .step (.refl _ hstart) hs
  exact ⟨1+n+1,.step (hprefix.trans hw') ht⟩

theorem exists_allowed_polygonal_arc (T : BallTrimSystem D) (d : Edge G → ℝ)
    (hd : ∀ e, 0 < d e) (e : Edge G) :
    ∃ a : Arc, a.start = D.vertexPoint e.source ∧ a.finish = D.vertexPoint e.target ∧
      a.IsPolygonal ∧ a.closedTrace ⊆ T.allowedRegion d e := by
  have hne : D.vertexPoint e.source ≠ D.vertexPoint e.target :=
    fun he => e.source_ne_target (D.vertexPoint_injective he)
  obtain ⟨n,f,γ,hn,hf0,hfn,hγ,htrace,hsub⟩ :=
    exists_simple_polygonal_path hne (T.exists_allowed_polygonal_walk d hd e)
  let a := Arc.ofSimplePath γ hγ
  have htr : a.closedTrace = Set.range γ := Arc.ofSimplePath_closedTrace γ hγ
  exact ⟨a,Arc.ofSimplePath_start γ hγ,Arc.ofSimplePath_finish γ hγ,
    ⟨n,f,htr.trans htrace⟩,htr.symm ▸ hsub⟩

end BallTrimSystem

/-- Every finite simple topological drawing admits a simple polygonal
redrawing with the same vertex positions and no new interior-meeting
pairs. Common endpoints are handled by mutually isolated balls and
radial spokes, not by assuming positive clearance at those endpoints. -/
theorem Drawing.exists_polygonal_redrawing (D : Drawing G) :
    ∃ D' : Drawing G, D'.vertexPoint = D.vertexPoint ∧
      (∀ e, (D'.curve e).IsPolygonal) ∧
      (∀ e f, D'.Crosses e f → D.Crosses e f) := by
  obtain ⟨T⟩ := D.exists_ballTrimSystem
  obtain ⟨d,hd,hclear⟩ := T.exists_core_clearances
  choose a ha0 ha1 hpoly hsub using fun e => T.exists_allowed_polygonal_arc d hd e
  let D' : Drawing G := {
    vertexPoint := D.vertexPoint
    vertexPoint_injective := D.vertexPoint_injective
    curve := a
    curve_start := ha0
    curve_finish := ha1
    no_unrelated_vertex := by
      intro e v hv₁ hv₂ t ht he
      have hmem : D.vertexPoint v ∈ (a e).closedTrace :=
        ⟨t,interiorParam_mem ht,he⟩
      exact T.allowedRegion_vertex d hd hclear e v hv₁ hv₂ (hsub e hmem) }
  refine ⟨D',rfl,hpoly,?_⟩
  intro e f hc
  by_contra hn
  obtain ⟨hne,s,t,hs,ht,he⟩ := hc
  have hm₁ : (a e).toFun s ∈ T.allowedRegion d e :=
    hsub e ⟨s,interiorParam_mem hs,rfl⟩
  have hm₂ : (a e).toFun s ∈ T.allowedRegion d f :=
    hsub f ⟨t,interiorParam_mem ht,he.symm⟩
  obtain ⟨v,hv⟩ := T.allowedRegion_meet_only_vertices d hd hclear e f hne hn hm₁ hm₂
  exact D'.interior_curve_ne_vertex e v s hs hv

end PSS.Topology

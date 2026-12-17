module

public import PSS.Topology.NormalizedMeshSetup

@[expose] public section
noncomputable section
namespace PSS.Topology

theorem closedCutPairs_finite_of_hitParams (cut a : Arc)
    (h0 : a.start ∉ cut.closedTrace) (h1 : a.finish ∉ cut.closedTrace)
    (hf : (a.cutHitParams cut.closedTrace).Finite) :
    (ClosedCutPairs cut a).Finite := by
  apply Set.Finite.of_injOn (f := Prod.snd) (t := a.cutHitParams cut.closedTrace)
  · rintro ⟨s,t⟩ ⟨⟨hs,ht⟩,he⟩
    have hm : a.toFun t ∈ cut.closedTrace := ⟨s,hs,he⟩
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun hh => h0 (by rw [← hh] at hm; exact hm))
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun hh => h1 (by rw [hh] at hm; exact hm))
    exact ⟨⟨ht0,ht1⟩,hm⟩
  · rintro ⟨s,t⟩ ⟨⟨hs,ht⟩,he⟩ ⟨u,v⟩ ⟨⟨hu,hv⟩,hf'⟩ htv
    change t=v at htv
    subst v
    exact Prod.ext (cut.injective_on_unit hs hu (he.trans hf'.symm)) rfl
  · exact hf

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

/-- Build the actual finite-event general position interface, rather
than requiring discreteness or injective coordinates as axioms. -/
theorem Drawing.cutGeneralPosition_of_finite_noCoincident (D : Drawing G)
    (cut : Arc) (hv : ∀ v, D.vertexPoint v ∉ cut.closedTrace)
    (hf : ∀ e, ((D.curve e).cutHitParams cut.closedTrace).Finite)
    (hn : D.NoCoincidentCutHits cut.closedTrace) :
    CutGeneralPosition D cut where
  discrete := fun e => (closedCutPairs_finite_of_hitParams cut (D.curve e)
    (by rw [D.curve_start]; exact hv _) (by rw [D.curve_finish]; exact hv _) (hf e)).isDiscrete
  noCoincidentEvents := by
    intro e f hne x y he
    have h1 : x.point = y.point := congrArg cut.toFun he
    have hx : (D.curve e).toFun x.edgeParam ∈ cut.closedTrace :=
      ⟨x.cutParam,interiorParam_mem x.cutParam_interior,x.point_eq⟩
    have hy : (D.curve f).toFun y.edgeParam ∈ cut.closedTrace :=
      ⟨y.cutParam,interiorParam_mem y.cutParam_interior,y.point_eq⟩
    exact hn e f hne x.edgeParam ⟨x.edgeParam_interior,hx⟩ y.edgeParam
      ⟨y.edgeParam_interior,hy⟩ (x.point_eq.symm.trans (h1.trans y.point_eq))

def segmentArc (a b : Point) (hne : a ≠ b) : Arc :=
  Arc.ofSimplePath (segmentPath a b) (segmentPath_injective hne)

theorem segmentArc_closedTrace (a b : Point) (hne : a ≠ b) :
    (segmentArc a b hne).closedTrace = closedSegment a b :=
  (Arc.ofSimplePath_closedTrace _ _).trans (segmentPath_range _ _)

namespace GenericTriangleSystem
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
variable (T : GenericTriangleSystem D C F)

/-- Every actual mesh side has a finite, totally ordered event family
in the normalized drawing. No coincidences remain across graph edges. -/
theorem cutGeneralPosition_on_mesh_side (M : Set (Set Point))
    (hsub : M ⊆ T.candidateSegments) (X : FiniteCutDrawing G (meshCuts M))
    (hv : X.val.vertexPoint = D.vertexPoint)
    (hn : X.val.NoCoincidentCutHits (meshCuts M))
    (i j : Option V × Fin 3) (hij : i ≠ j)
    (hs : closedSegment (T.corner i) (T.corner j) ∈ M) :
    CutGeneralPosition X.val (segmentArc (T.corner i) (T.corner j)
      (fun h => hij (T.corner_injective h))) := by
  let cut := segmentArc (T.corner i) (T.corner j) (fun h => hij (T.corner_injective h))
  have htrace : cut.closedTrace = closedSegment (T.corner i) (T.corner j) :=
    segmentArc_closedTrace _ _ _
  have hsubset : cut.closedTrace ⊆ meshCuts M := by
    rw [htrace]
    exact fun _ hz => Set.mem_iUnion.mpr ⟨⟨_,hs⟩,hz⟩
  apply X.val.cutGeneralPosition_of_finite_noCoincident cut
  · intro v
    rw [hv,htrace]
    exact fun h => T.vertex_notMem_meshRegion v ((hsub hs).2 h)
  · intro e
    exact (X.property e).subset (fun _ ht => ⟨ht.1,hsubset ht.2⟩)
  · exact Drawing.noCoincidentCutHits_subset hn hsubset

end GenericTriangleSystem
end PSS.Topology

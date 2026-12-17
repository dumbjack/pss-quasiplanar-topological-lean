module

public import PSS.Topology.ArcSpliceCutDecrease

@[expose] public section

noncomputable section
namespace PSS.Topology

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

/-- A return to one fixed side of a triangle. This does not require
a Jordan region or a choice of an enclosed lune. -/
structure SideReturn (D : Drawing G) (side T : Set Point) where
  edge : Edge G
  J : ArcInterval
  lo_interior : 0 < J.lo
  hi_interior : J.hi < 1
  lo_mem : (D.curve edge).toFun J.lo ∈ side
  hi_mem : (D.curve edge).toFun J.hi ∈ side
  inside : ∀ t ∈ Set.Ioo J.lo J.hi, (D.curve edge).toFun t ∈ T

namespace SideReturn
variable {D : Drawing G} {side T : Set Point}

def leftCoord (R : SideReturn D side T) (c : Point → ℝ) : ℝ :=
  min (c ((D.curve R.edge).toFun R.J.lo)) (c ((D.curve R.edge).toFun R.J.hi))

def rightCoord (R : SideReturn D side T) (c : Point → ℝ) : ℝ :=
  max (c ((D.curve R.edge).toFun R.J.lo)) (c ((D.curve R.edge).toFun R.J.hi))

def base (R : SideReturn D side T) (c : Point → ℝ) : Set Point :=
  {x | x ∈ side ∧ c x ∈ Set.Icc (R.leftCoord c) (R.rightCoord c)}

def wall (R : SideReturn D side T) : Set Point :=
  (D.curve R.edge).toFun '' Set.Icc R.J.lo R.J.hi

def weight (R : SideReturn D side T) (c : Point → ℝ) (C : Finset ℝ) : ℕ :=
  (C.filter fun x => x ∈ Set.Icc (R.leftCoord c) (R.rightCoord c)).card

theorem left_mem_events (R : SideReturn D side T) (c : Point → ℝ) (C : Finset ℝ)
    (hC : ∀ P : SideReturn D side T,
      c ((D.curve P.edge).toFun P.J.lo) ∈ C ∧
      c ((D.curve P.edge).toFun P.J.hi) ∈ C) :
    R.leftCoord c ∈ C := by
  unfold leftCoord
  rcases le_total (c ((D.curve R.edge).toFun R.J.lo))
    (c ((D.curve R.edge).toFun R.J.hi)) with h | h
  · rw [min_eq_left h]; exact (hC R).1
  · rw [min_eq_right h]; exact (hC R).2

theorem weight_lt_of_strict_inner (R P : SideReturn D side T)
    (c : Point → ℝ) (C : Finset ℝ)
    (hC : ∀ Q : SideReturn D side T,
      c ((D.curve Q.edge).toFun Q.J.lo) ∈ C ∧
      c ((D.curve Q.edge).toFun Q.J.hi) ∈ C)
    (hl : R.leftCoord c < P.leftCoord c)
    (hr : P.rightCoord c < R.rightCoord c) :
    P.weight c C < R.weight c C := by
  classical
  unfold weight
  apply Finset.card_lt_card
  have hsub : C.filter (fun x => x ∈ Set.Icc (P.leftCoord c) (P.rightCoord c)) ⊆
      C.filter (fun x => x ∈ Set.Icc (R.leftCoord c) (R.rightCoord c)) := by
    intro x hx
    obtain ⟨hc,hx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hc,hl.le.trans hx.1,hx.2.trans hr.le⟩
  apply (Finset.ssubset_iff_of_subset hsub).mpr
  refine ⟨R.leftCoord c,Finset.mem_filter.mpr ⟨R.left_mem_events c C hC,le_rfl,?_⟩,?_⟩
  · exact min_le_max
  · intro h
    exact (not_le_of_gt hl) (Finset.mem_filter.mp h).2.1

theorem exists_minimum (c : Point → ℝ) (C : Finset ℝ)
    (hex : Nonempty (SideReturn D side T)) :
    ∃ R : SideReturn D side T, ∀ P : SideReturn D side T, R.weight c C ≤ P.weight c C := by
  obtain ⟨R,_,h⟩ := exists_measure_minimum (fun _ : SideReturn D side T => True)
    (fun P => P.weight c C) ⟨hex.some,trivial⟩
  exact ⟨R,fun P => h P trivial⟩

theorem strict_coords_of_base_not_wall (R : SideReturn D side T)
    (c : Point → ℝ) (hc : Set.InjOn c side) {x : Point}
    (hx : x ∈ R.base c) (hw : x ∉ R.wall) :
    R.leftCoord c < c x ∧ c x < R.rightCoord c := by
  have ha : (D.curve R.edge).toFun R.J.lo ∈ R.wall := ⟨R.J.lo,⟨le_rfl,R.J.lo_lt_hi.le⟩,rfl⟩
  have hb : (D.curve R.edge).toFun R.J.hi ∈ R.wall := ⟨R.J.hi,⟨R.J.lo_lt_hi.le,le_rfl⟩,rfl⟩
  have hneA : c x ≠ c ((D.curve R.edge).toFun R.J.lo) := by
    intro h
    exact hw ((hc hx.1 R.lo_mem h).symm ▸ ha)
  have hneB : c x ≠ c ((D.curve R.edge).toFun R.J.hi) := by
    intro h
    exact hw ((hc hx.1 R.hi_mem h).symm ▸ hb)
  have hmin : c x ≠ R.leftCoord c := by
    unfold leftCoord
    rcases le_total (c ((D.curve R.edge).toFun R.J.lo))
      (c ((D.curve R.edge).toFun R.J.hi)) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hmax : c x ≠ R.rightCoord c := by
    unfold rightCoord
    rcases le_total (c ((D.curve R.edge).toFun R.J.lo))
      (c ((D.curve R.edge).toFun R.J.hi)) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  exact ⟨lt_of_le_of_ne hx.2.1 hmin.symm,lt_of_le_of_ne hx.2.2 hmax⟩

theorem avoids_wall_of_nonCrossing (R : SideReturn D side T)
    (f : Edge G) (hf : f ≠ R.edge) (hn : ¬ D.Crosses R.edge f) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, (D.curve f).toFun x ∉ R.wall := by
  intro x hx hm
  exact (Set.disjoint_left.mp
    (D.trimmed_disjoint_nonCrossing R.edge f hf.symm hn R.J.lo R.J.hi
      R.lo_interior R.hi_interior)) hm ⟨x,hx,rfl⟩

/-- Shortest base by finite event count rules out every nested return
of a noncrossing edge. No Jordan subregion inclusion is needed. -/
theorem no_nested_return_of_minimum (R : SideReturn D side T)
    (c : Point → ℝ) (C : Finset ℝ) (hc : Set.InjOn c side)
    (hC : ∀ P : SideReturn D side T,
      c ((D.curve P.edge).toFun P.J.lo) ∈ C ∧
      c ((D.curve P.edge).toFun P.J.hi) ∈ C)
    (hmin : ∀ P : SideReturn D side T, R.weight c C ≤ P.weight c C)
    (U : Set Point) (hUT : U ⊆ T)
    (f : Edge G) (hf : f ≠ R.edge) (hn : ¬ D.Crosses R.edge f) :
    ¬ ∃ J : ArcInterval, 0 < J.lo ∧ J.hi < 1 ∧
      ((D.curve f).restrictInterval J).start ∈ R.base c ∧
      ((D.curve f).restrictInterval J).finish ∈ R.base c ∧
      ((D.curve f).restrictInterval J).start ≠ ((D.curve f).restrictInterval J).finish ∧
      ∀ x ∈ Set.Ioo J.lo J.hi, (D.curve f).toFun x ∈ U := by
  rintro ⟨J,h0,h1,hs,ht,_,hi⟩
  rw [Arc.restrictInterval_start] at hs
  rw [Arc.restrictInterval_finish] at ht
  have hL := R.strict_coords_of_base_not_wall c hc hs
    (R.avoids_wall_of_nonCrossing f hf hn J.lo ⟨J.lo_nonneg,J.lo_lt_hi.le.trans J.hi_le_one⟩)
  have hR := R.strict_coords_of_base_not_wall c hc ht
    (R.avoids_wall_of_nonCrossing f hf hn J.hi ⟨J.lo_nonneg.trans J.lo_lt_hi.le,J.hi_le_one⟩)
  let P : SideReturn D side T := ⟨f,J,h0,h1,hs.1,ht.1,fun x hx => hUT (hi x hx)⟩
  have hl : R.leftCoord c < P.leftCoord c := lt_min hL.1 hR.1
  have hr : P.rightCoord c < R.rightCoord c := max_lt hL.2 hR.2
  exact (not_lt_of_ge (hmin P)) (R.weight_lt_of_strict_inner P c C hC hl hr)

/-- A minimum-base return has safe base, provided the enclosed open
region exists and transverse contacts with the base enter the region.
The earlier strict sublune containment hypothesis is eliminated. -/
theorem safe_base_of_minimum (R : SideReturn D side T)
    (c : Point → ℝ) (C : Finset ℝ) (hc : Set.InjOn c side)
    (hC : ∀ P : SideReturn D side T,
      c ((D.curve P.edge).toFun P.J.lo) ∈ C ∧
      c ((D.curve P.edge).toFun P.J.hi) ∈ C)
    (hmin : ∀ P : SideReturn D side T, R.weight c C ≤ P.weight c C)
    (U : Set Point) (hU : IsOpen U) (hUT : U ⊆ T)
    (hfront : frontier U ⊆ R.base c ∪ R.wall)
    (hvertex : ∀ v, D.vertexPoint v ∉ R.base c)
    (houtside : ∀ v, D.vertexPoint v ∉ U)
    (hentry : ∀ f : Edge G, f ≠ R.edge → ¬ D.Crosses R.edge f →
      ¬ Disjoint (D.curve f).closedTrace (R.base c) →
      ¬ Disjoint (D.curve f).closedTrace U) :
    Disjoint (R.base c) (D.nonCrossingObstacles R.edge) :=
  D.safe_base_of_no_returns R.edge U (R.base c) R.wall hU hfront hvertex
    (R.avoids_wall_of_nonCrossing) houtside hentry
    (R.no_nested_return_of_minimum c C hc hC hmin U hUT)


/-- The event-coordinate finset is constructed from the actual finite
intersection parameters of the drawing. -/
def eventCoords (D : Drawing G) (side : Set Point) (c : Point → ℝ)
    (hfin : ∀ e : Edge G, ((D.curve e).cutHitParams side).Finite) : Finset ℝ := by
  classical
  exact Finset.univ.biUnion (fun e : Edge G =>
    (hfin e).toFinset.image (fun t => c ((D.curve e).toFun t)))

theorem endpoints_mem_eventCoords (R : SideReturn D side T) (c : Point → ℝ)
    (hfin : ∀ e : Edge G, ((D.curve e).cutHitParams side).Finite) :
    c ((D.curve R.edge).toFun R.J.lo) ∈ eventCoords D side c hfin ∧
      c ((D.curve R.edge).toFun R.J.hi) ∈ eventCoords D side c hfin := by
  classical
  constructor
  · unfold eventCoords
    exact Finset.mem_biUnion.mpr ⟨R.edge,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨R.J.lo,(hfin R.edge).mem_toFinset.mpr
        ⟨⟨R.lo_interior,R.J.lo_lt_hi.trans R.hi_interior⟩,R.lo_mem⟩,rfl⟩⟩
  · unfold eventCoords
    exact Finset.mem_biUnion.mpr ⟨R.edge,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨R.J.hi,(hfin R.edge).mem_toFinset.mpr
        ⟨⟨R.lo_interior.trans R.J.lo_lt_hi,R.hi_interior⟩,R.hi_mem⟩,rfl⟩⟩

theorem base_compact (R : SideReturn D side T) (c : Point → ℝ)
    (hc : Continuous c) (hs : IsCompact side) : IsCompact (R.base c) := by
  exact hs.inter_right (isClosed_Icc.preimage hc)

/-- The safe base tube is constructed from finite cut hits rather than
an externally supplied minimum-lune predicate. The only topological
input here is the open region and its local entry property. -/
theorem exists_minimum_safe_tube (c : Point → ℝ)
    (hc : Continuous c) (hi : Set.InjOn c side) (hs : IsCompact side)
    (hfin : ∀ e : Edge G, ((D.curve e).cutHitParams side).Finite)
    (hex : Nonempty (SideReturn D side T))
    (hregion : ∀ R : SideReturn D side T, ∃ U : Set Point,
      IsOpen U ∧ U ⊆ T ∧ frontier U ⊆ R.base c ∪ R.wall ∧
      (∀ v, D.vertexPoint v ∉ R.base c) ∧
      (∀ v, D.vertexPoint v ∉ U) ∧
      (∀ f : Edge G, f ≠ R.edge → ¬ D.Crosses R.edge f →
        ¬ Disjoint (D.curve f).closedTrace (R.base c) →
        ¬ Disjoint (D.curve f).closedTrace U)) :
    ∃ R : SideReturn D side T, ∃ r : ℝ, 0 < r ∧
      Disjoint (Metric.thickening r (R.base c)) (D.nonCrossingObstacles R.edge) := by
  let C := eventCoords D side c hfin
  obtain ⟨R,hmin⟩ := exists_minimum c C hex
  obtain ⟨U,hU,hUT,hfront,hv,ho,he⟩ := hregion R
  have hsafe := R.safe_base_of_minimum c C hi (fun P => P.endpoints_mem_eventCoords c hfin)
    hmin U hU hUT hfront hv ho he
  obtain ⟨r,hr,hdis⟩ := D.exists_safe_base_tube R.edge (R.base c)
    (R.base_compact c hc hs) hsafe
  exact ⟨R,r,hr,hdis⟩

end SideReturn
end PSS.Topology

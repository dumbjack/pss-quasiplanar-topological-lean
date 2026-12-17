module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

noncomputable section

namespace PSS
namespace Topology

abbrev Point := ℝ × ℝ

def IsArcParam (t : ℝ) : Prop := t ∈ Set.Icc (0 : ℝ) 1
def IsInteriorParam (t : ℝ) : Prop := 0 < t ∧ t < 1
def IsEndpointParam (t : ℝ) : Prop := t = 0 ∨ t = 1

theorem interiorParam_mem {t : ℝ} (h : IsInteriorParam t) : IsArcParam t :=
  ⟨le_of_lt h.1, le_of_lt h.2⟩

theorem endpointParam_mem {t : ℝ} (h : IsEndpointParam t) : IsArcParam t := by
  rcases h with h | h
  · subst t
    norm_num [IsArcParam]
  · subst t
    norm_num [IsArcParam]

theorem endpoint_param_not_interior (t : ℝ)
    (he : IsEndpointParam t) (hi : IsInteriorParam t) : False := by
  rcases he with h | h
  · exact (lt_irrefl (0 : ℝ)) (by simpa [h] using hi.1)
  · exact (lt_irrefl (1 : ℝ)) (by simpa [h] using hi.2)

/-- A topological arc is represented by a continuous real-parameter curve
whose restriction to [0,1] is injective. Only the restriction to [0,1]
is geometrically relevant. -/
structure Arc where
  toFun : ℝ → Point
  continuous_toFun : Continuous toFun
  injective_on_unit : Set.InjOn toFun (Set.Icc (0 : ℝ) 1)

namespace Arc

def start (a : Arc) : Point := a.toFun 0
def finish (a : Arc) : Point := a.toFun 1

theorem start_ne_finish (a : Arc) : a.start ≠ a.finish := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h01 : (0 : ℝ) = 1 := a.injective_on_unit h0 h1 h
  norm_num at h01

theorem param_eq_of_point_eq (a : Arc) {s t : ℝ}
    (hs : IsArcParam s) (ht : IsArcParam t)
    (h : a.toFun s = a.toFun t) : s = t :=
  a.injective_on_unit hs ht h

theorem endpoint_value_eq_start_or_finish (a : Arc) {t : ℝ}
    (h : IsEndpointParam t) :
    a.toFun t = a.start ∨ a.toFun t = a.finish := by
  rcases h with h | h
  · subst t
    exact Or.inl rfl
  · subst t
    exact Or.inr rfl

end Arc

/-- Two arcs meet in their interiors. Both parameters are strictly between
0 and 1, so endpoint-only contacts are excluded. -/
def InteriorMeet (a b : Arc) : Prop :=
  ∃ s t : ℝ,
    IsInteriorParam s ∧ IsInteriorParam t ∧ a.toFun s = b.toFun t

/-- The arcs meet at a point where at least one parameter is an endpoint.
Both parameters are required to lie in the represented closed interval. -/
def EndpointIntersection (a b : Arc) : Prop :=
  ∃ s t : ℝ,
    IsArcParam s ∧ IsArcParam t ∧
    (IsEndpointParam s ∨ IsEndpointParam t) ∧ a.toFun s = b.toFun t

/-- The arcs share an endpoint (endpoint-to-endpoint intersection). -/
def SharedEndpoint (a b : Arc) : Prop :=
  ∃ s t : ℝ,
    IsEndpointParam s ∧ IsEndpointParam t ∧ a.toFun s = b.toFun t

/-- An endpoint of one arc meets an interior point of the other. -/
def EndpointInteriorIntersection (a b : Arc) : Prop :=
  ∃ s t : ℝ,
    ((IsEndpointParam s ∧ IsInteriorParam t) ∨
      (IsInteriorParam s ∧ IsEndpointParam t)) ∧
    a.toFun s = b.toFun t

theorem InteriorMeet.symm {a b : Arc} (h : InteriorMeet a b) :
    InteriorMeet b a := by
  rcases h with ⟨s, t, hs, ht, hst⟩
  exact ⟨t, s, ht, hs, hst.symm⟩

theorem EndpointIntersection.symm {a b : Arc}
    (h : EndpointIntersection a b) : EndpointIntersection b a := by
  rcases h with ⟨s, t, hs, ht, hend, hst⟩
  refine ⟨t, s, ht, hs, ?_, hst.symm⟩
  rcases hend with hsE | htE
  · exact Or.inr hsE
  · exact Or.inl htE

theorem SharedEndpoint.symm {a b : Arc}
    (h : SharedEndpoint a b) : SharedEndpoint b a := by
  rcases h with ⟨s, t, hs, ht, hst⟩
  exact ⟨t, s, ht, hs, hst.symm⟩

theorem EndpointInteriorIntersection.symm {a b : Arc}
    (h : EndpointInteriorIntersection a b) :
    EndpointInteriorIntersection b a := by
  rcases h with ⟨s, t, hst, hp⟩
  refine ⟨t, s, ?_, hp.symm⟩
  rcases hst with h | h
  · exact Or.inr ⟨h.2, h.1⟩
  · exact Or.inl ⟨h.2, h.1⟩

theorem sharedEndpoint_is_endpointIntersection {a b : Arc}
    (h : SharedEndpoint a b) : EndpointIntersection a b := by
  rcases h with ⟨s, t, hs, ht, hst⟩
  exact ⟨s, t, endpointParam_mem hs, endpointParam_mem ht, Or.inl hs, hst⟩

theorem endpointIntersection_cases {a b : Arc}
    (h : EndpointIntersection a b) :
    SharedEndpoint a b ∨ EndpointInteriorIntersection a b := by
  rcases h with ⟨s, t, hs, ht, hend, hst⟩
  rcases hend with hsE | htE
  · by_cases htE : IsEndpointParam t
    · exact Or.inl ⟨s, t, hsE, htE, hst⟩
    · have htI : IsInteriorParam t := by
        rcases ht with ⟨ht0, ht1⟩
        constructor
        · exact lt_of_le_of_ne ht0 (Ne.symm (by
            intro h0
            exact htE (Or.inl h0)))
        · exact lt_of_le_of_ne ht1 (by
            intro h1
            exact htE (Or.inr h1))
      exact Or.inr ⟨s, t, Or.inl ⟨hsE, htI⟩, hst⟩
  · by_cases hsE : IsEndpointParam s
    · exact Or.inl ⟨s, t, hsE, htE, hst⟩
    · have hsI : IsInteriorParam s := by
        rcases hs with ⟨hs0, hs1⟩
        constructor
        · exact lt_of_le_of_ne hs0 (Ne.symm (by
            intro h0
            exact hsE (Or.inl h0)))
        · exact lt_of_le_of_ne hs1 (by
            intro h1
            exact hsE (Or.inr h1))
      exact Or.inr ⟨s, t, Or.inr ⟨hsI, htE⟩, hst⟩

/-- A canonical orientation of an undirected edge, using the vertex order. -/
def Edge {V : Type*} [LinearOrder V] (G : SimpleGraph V) :=
  {p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2}

namespace Edge

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}

def source (e : Edge G) : V := e.1.1
def target (e : Edge G) : V := e.1.2

theorem source_lt_target (e : Edge G) : e.source < e.target := e.2.1

theorem source_ne_target (e : Edge G) : e.source ≠ e.target :=
  ne_of_lt e.source_lt_target

noncomputable instance instFintype [Fintype V] : Fintype (Edge G) := by
  classical
  letI : Finite (Edge G) :=
    Finite.of_injective (fun e : Edge G => e.1) Subtype.val_injective
  exact Fintype.ofFinite (Edge G)

end Edge

/-- Number of undirected edges, using the canonical orientation by vertex order. -/
def edgeCount {V : Type*} [LinearOrder V] [Fintype V]
    (G : SimpleGraph V) : ℕ :=
  Fintype.card (Edge G)

/-- A drawing of a finite simple graph by simple topological arcs in the plane.
The vertex map is injective; every edge arc has the prescribed endpoints; and
no edge interior passes through a non-incident vertex. -/
structure Drawing {V : Type*} [LinearOrder V] (G : SimpleGraph V) where
  vertexPoint : V → Point
  vertexPoint_injective : Function.Injective vertexPoint
  curve : Edge G → Arc
  curve_start : ∀ e, (curve e).start = vertexPoint e.source
  curve_finish : ∀ e, (curve e).finish = vertexPoint e.target
  no_unrelated_vertex : ∀ e v, v ≠ e.source → v ≠ e.target →
    ∀ t, IsInteriorParam t → (curve e).toFun t ≠ vertexPoint v

namespace Drawing

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V} (D : Drawing G)

theorem interior_curve_ne_vertex (e : Edge G) (v : V) (t : ℝ)
    (ht : IsInteriorParam t) :
    (D.curve e).toFun t ≠ D.vertexPoint v := by
  by_cases hsrc : v = e.source
  · subst v
    intro h
    have h0 : (D.curve e).toFun 0 = D.vertexPoint e.source := by
      simpa [Arc.start] using D.curve_start e
    have hparam : t = 0 :=
      (D.curve e).param_eq_of_point_eq (interiorParam_mem ht) (endpointParam_mem (Or.inl rfl))
        (h.trans h0.symm)
    exact endpoint_param_not_interior t (Or.inl hparam) ht
  · by_cases htgt : v = e.target
    · subst v
      intro h
      have h1 : (D.curve e).toFun 1 = D.vertexPoint e.target := by
        simpa [Arc.finish] using D.curve_finish e
      have hparam : t = 1 :=
        (D.curve e).param_eq_of_point_eq (interiorParam_mem ht) (endpointParam_mem (Or.inr rfl))
          (h.trans h1.symm)
      exact endpoint_param_not_interior t (Or.inr hparam) ht
    · exact D.no_unrelated_vertex e v hsrc htgt t ht

theorem no_endpoint_interior_intersection (e f : Edge G) :
    ¬ EndpointInteriorIntersection (D.curve e) (D.curve f) := by
  intro h
  rcases h with ⟨s, t, hcase, hEq⟩
  rcases hcase with ⟨hsE, htI⟩ | ⟨hsI, htE⟩
  · rcases hsE with hs0 | hs1
    · have he : (D.curve e).toFun s = D.vertexPoint e.source := by
        simpa [hs0, Arc.start] using D.curve_start e
      have hf : (D.curve f).toFun t = D.vertexPoint e.source :=
        hEq.symm.trans he
      exact D.interior_curve_ne_vertex f e.source t htI hf
    · have he : (D.curve e).toFun s = D.vertexPoint e.target := by
        simpa [hs1, Arc.finish] using D.curve_finish e
      have hf : (D.curve f).toFun t = D.vertexPoint e.target :=
        hEq.symm.trans he
      exact D.interior_curve_ne_vertex f e.target t htI hf
  · rcases htE with ht0 | ht1
    · have hf : (D.curve f).toFun t = D.vertexPoint f.source := by
        simpa [ht0, Arc.start] using D.curve_start f
      have he : (D.curve e).toFun s = D.vertexPoint f.source :=
        hEq.trans hf
      exact D.interior_curve_ne_vertex e f.source s hsI he
    · have hf : (D.curve f).toFun t = D.vertexPoint f.target := by
        simpa [ht1, Arc.finish] using D.curve_finish f
      have he : (D.curve e).toFun s = D.vertexPoint f.target :=
        hEq.trans hf
      exact D.interior_curve_ne_vertex e f.target s hsI he

/-- Two distinct graph edges cross in the paper's non-endpoint-intersection
convention iff their arc interiors meet. Endpoint-only contacts are excluded.
The separate no-touching/general-position normalization is a later obligation. -/
def Crosses (e f : Edge G) : Prop :=
  e ≠ f ∧ InteriorMeet (D.curve e) (D.curve f)

/-- Any intersection involving an endpoint parameter, kept separate from crossing. -/
def HasEndpointIntersection (e f : Edge G) : Prop :=
  EndpointIntersection (D.curve e) (D.curve f)

/-- The edges share a graph-drawing endpoint. -/
def SharesEndpoint (e f : Edge G) : Prop :=
  SharedEndpoint (D.curve e) (D.curve f)

/-- The underlying graph edges have a common vertex. -/
def GraphEdgesShareVertex (e f : Edge G) : Prop :=
  e.source = f.source ∨ e.source = f.target ∨
    e.target = f.source ∨ e.target = f.target

theorem sharesEndpoint_iff_graphEdgesShareVertex (e f : Edge G) :
    D.SharesEndpoint e f ↔ GraphEdgesShareVertex e f := by
  constructor
  · intro h
    rcases h with ⟨s, t, hs, ht, hEq⟩
    rcases Arc.endpoint_value_eq_start_or_finish (D.curve e) hs with hs0 | hs1
    · rcases Arc.endpoint_value_eq_start_or_finish (D.curve f) ht with ht0 | ht1
      · apply Or.inl
        apply D.vertexPoint_injective
        calc
          D.vertexPoint e.source = (D.curve e).toFun s :=
            (hs0.trans (D.curve_start e)).symm
          _ = (D.curve f).toFun t := hEq
          _ = D.vertexPoint f.source := ht0.trans (D.curve_start f)
      · apply Or.inr
        apply Or.inl
        apply D.vertexPoint_injective
        calc
          D.vertexPoint e.source = (D.curve e).toFun s :=
            (hs0.trans (D.curve_start e)).symm
          _ = (D.curve f).toFun t := hEq
          _ = D.vertexPoint f.target := ht1.trans (D.curve_finish f)
    · rcases Arc.endpoint_value_eq_start_or_finish (D.curve f) ht with ht0 | ht1
      · apply Or.inr
        apply Or.inr
        apply Or.inl
        apply D.vertexPoint_injective
        calc
          D.vertexPoint e.target = (D.curve e).toFun s :=
            (hs1.trans (D.curve_finish e)).symm
          _ = (D.curve f).toFun t := hEq
          _ = D.vertexPoint f.source := ht0.trans (D.curve_start f)
      · apply Or.inr
        apply Or.inr
        apply Or.inr
        apply D.vertexPoint_injective
        calc
          D.vertexPoint e.target = (D.curve e).toFun s :=
            (hs1.trans (D.curve_finish e)).symm
          _ = (D.curve f).toFun t := hEq
          _ = D.vertexPoint f.target := ht1.trans (D.curve_finish f)
  · intro h
    rcases h with h | h | h | h
    · refine ⟨0, 0, Or.inl rfl, Or.inl rfl, ?_⟩
      calc
        (D.curve e).toFun 0 = D.vertexPoint e.source := by
          simpa [Arc.start] using D.curve_start e
        _ = D.vertexPoint f.source := by rw [h]
        _ = (D.curve f).toFun 0 := by
          simpa [Arc.start] using (D.curve_start f).symm
    · refine ⟨0, 1, Or.inl rfl, Or.inr rfl, ?_⟩
      calc
        (D.curve e).toFun 0 = D.vertexPoint e.source := by
          simpa [Arc.start] using D.curve_start e
        _ = D.vertexPoint f.target := by rw [h]
        _ = (D.curve f).toFun 1 := by
          simpa [Arc.finish] using (D.curve_finish f).symm
    · refine ⟨1, 0, Or.inr rfl, Or.inl rfl, ?_⟩
      calc
        (D.curve e).toFun 1 = D.vertexPoint e.target := by
          simpa [Arc.finish] using D.curve_finish e
        _ = D.vertexPoint f.source := by rw [h]
        _ = (D.curve f).toFun 0 := by
          simpa [Arc.start] using (D.curve_start f).symm
    · refine ⟨1, 1, Or.inr rfl, Or.inr rfl, ?_⟩
      calc
        (D.curve e).toFun 1 = D.vertexPoint e.target := by
          simpa [Arc.finish] using D.curve_finish e
        _ = D.vertexPoint f.target := by rw [h]
        _ = (D.curve f).toFun 1 := by
          simpa [Arc.finish] using (D.curve_finish f).symm

theorem endpointIntersection_iff_sharesEndpoint (e f : Edge G) :
    D.HasEndpointIntersection e f ↔ D.SharesEndpoint e f := by
  constructor
  · intro h
    rcases endpointIntersection_cases h with hshared | hinterior
    · exact hshared
    · exact False.elim (D.no_endpoint_interior_intersection e f hinterior)
  · intro h
    exact sharedEndpoint_is_endpointIntersection h

theorem endpointIntersection_iff_graphEdgesShareVertex (e f : Edge G) :
    D.HasEndpointIntersection e f ↔ GraphEdgesShareVertex e f :=
  (D.endpointIntersection_iff_sharesEndpoint e f).trans
    (D.sharesEndpoint_iff_graphEdgesShareVertex e f)

theorem crosses_symm {e f : Edge G} (h : D.Crosses e f) :
    D.Crosses f e := by
  exact ⟨Ne.symm h.1, h.2.symm⟩

theorem crosses_irrefl (e : Edge G) : ¬ D.Crosses e e := by
  intro h
  exact h.1 rfl

/-- The crossing graph: vertices are original graph edges; adjacency means
interior crossing. -/
def crossingGraph : SimpleGraph (Edge G) where
  Adj := D.Crosses
  symm := ⟨by
    intro e f h
    exact D.crosses_symm h⟩
  loopless := ⟨by
    intro e h
    exact D.crosses_irrefl e h⟩

@[simp] theorem crossingGraph_adj_iff (e f : Edge G) :
    D.crossingGraph.Adj e f ↔ D.Crosses e f := Iff.rfl

/-- A crossing family of size k is an injective k-tuple of pairwise-crossing edges. -/
def HasCrossingFamily (k : ℕ) : Prop :=
  ∃ f : Fin k → Edge G,
    Function.Injective f ∧
    ∀ i j, i ≠ j → D.Crosses (f i) (f j)

/-- The drawing is k-quasiplanar in the convention of the 2026 paper:
there are no k pairwise-crossing edges. We record k ≥ 2 explicitly. -/
def IsKQuasiplanar (k : ℕ) : Prop :=
  2 ≤ k ∧ ¬ D.HasCrossingFamily k

end Drawing

end Topology
end PSS

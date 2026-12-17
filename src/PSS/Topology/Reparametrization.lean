module

public import PSS.Topology.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

noncomputable section

namespace PSS
namespace Topology

/-- An increasing change of parameter on a topological arc.  It is required
to preserve the closed unit interval bijectively and its interior bijectively.
This captures the fact that an arc is a geometric trace, not a preferred
speed or parameterization. -/
structure ArcReparametrization where
  toFun : ℝ → ℝ
  continuous_toFun : Continuous toFun
  mapsUnit : ∀ {t}, IsArcParam t → IsArcParam (toFun t)
  injectiveUnit : ∀ {s t}, IsArcParam s → IsArcParam t →
    toFun s = toFun t → s = t
  surjectiveUnit : ∀ {t}, IsArcParam t →
    ∃ s, IsArcParam s ∧ toFun s = t
  mapsInterior : ∀ {t}, IsInteriorParam t →
    IsInteriorParam (toFun t)
  surjectiveInterior : ∀ {t}, IsInteriorParam t →
    ∃ s, IsInteriorParam s ∧ toFun s = t
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1

namespace ArcReparametrization

/-- The identity change of parameter. -/
def identity : ArcReparametrization where
  toFun := id
  continuous_toFun := continuous_id
  mapsUnit := by
    intro t ht
    simpa using ht
  injectiveUnit := by
    intro s t hs ht h
    exact h
  surjectiveUnit := by
    intro t ht
    exact ⟨t, ht, rfl⟩
  mapsInterior := by
    intro t ht
    simpa using ht
  surjectiveInterior := by
    intro t ht
    exact ⟨t, ht, rfl⟩
  map_zero := rfl
  map_one := rfl

/-- Cubic reparameterization.  It is a strictly increasing bijection of
[0,1] onto itself, but it changes the parameter of every interior point. -/
def cube : ArcReparametrization where
  toFun := fun t => t * t * t
  continuous_toFun := by fun_prop
  mapsUnit := by
    intro t ht
    constructor
    · exact mul_nonneg (mul_nonneg ht.1 ht.1) ht.1
    · have hprod : 0 ≤ (1 - t) * (1 + t + t * t) :=
        mul_nonneg (sub_nonneg.mpr ht.2) (by
          have ht0 : 0 ≤ t := ht.1
          positivity)
      nlinarith
  injectiveUnit := by
    intro s t hs ht h
    have hfactor : (s - t) * (s * s + s * t + t * t) = 0 := by
      nlinarith [h]
    by_cases hs0 : s = 0
    · have ht0 : t = 0 := by
        by_contra htne
        have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
        have hprod : 0 < t * t * t :=
          mul_pos (mul_pos htpos htpos) htpos
        have h' : 0 = t * t * t := by simpa [hs0] using h
        linarith
      exact hs0.trans ht0.symm
    · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hsum : 0 < s * s + s * t + t * t := by
        have hss : 0 < s * s := mul_pos hspos hspos
        have hst0 : 0 ≤ s * t := mul_nonneg (le_of_lt hspos) ht.1
        have htt : 0 ≤ t * t := mul_self_nonneg t
        linarith
      rcases mul_eq_zero.mp hfactor with hst | hquad
      · exact sub_eq_zero.mp hst
      · exact False.elim (not_lt_of_ge (le_of_eq hquad) hsum)
  surjectiveUnit := by
    intro y hy
    have hcont : ContinuousOn (fun t : ℝ => t * t * t) (Set.Icc (0 : ℝ) 1) := by
      fun_prop
    have hy' : y ∈ Set.Icc ((0 : ℝ) * 0 * 0) (1 * 1 * 1) := by
      simpa [IsArcParam] using hy
    have hmem : y ∈ (fun t : ℝ => t * t * t) '' Set.Icc (0 : ℝ) 1 :=
      (intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont) hy'
    rcases hmem with ⟨t, ht, hty⟩
    exact ⟨t, ht, hty⟩
  mapsInterior := by
    intro t ht
    constructor
    · exact mul_pos (mul_pos ht.1 ht.1) ht.1
    · have hprod : 0 < (1 - t) * (1 + t + t * t) :=
        mul_pos (sub_pos.mpr ht.2) (by
          have ht0 : 0 < t := ht.1
          positivity)
      nlinarith
  surjectiveInterior := by
    intro y hy
    have hcont : ContinuousOn (fun t : ℝ => t * t * t) (Set.Icc (0 : ℝ) 1) := by
      fun_prop
    have hy' : y ∈ Set.Icc ((0 : ℝ) * 0 * 0) (1 * 1 * 1) := by
      simpa [IsArcParam] using interiorParam_mem hy
    have hmem : y ∈ (fun t : ℝ => t * t * t) '' Set.Icc (0 : ℝ) 1 :=
      (intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont) hy'
    obtain ⟨t, ht, hty⟩ := hmem
    change t * t * t = y at hty
    have hne0 : t ≠ 0 := by
      intro ht0
      subst t
      norm_num at hty
      change 0 = y at hty
      exact (ne_of_gt hy.1) hty.symm
    have hne1 : t ≠ 1 := by
      intro ht1
      subst t
      norm_num at hty
      change 1 = y at hty
      exact (ne_of_lt hy.2) hty.symm
    have htint : IsInteriorParam t := by
      constructor
      · exact lt_of_le_of_ne ht.1 (Ne.symm hne0)
      · exact lt_of_le_of_ne ht.2 hne1
    exact ⟨t, htint, hty⟩
  map_zero := by norm_num
  map_one := by norm_num

end ArcReparametrization

namespace Arc

/-- Reparameterize an arc without changing its geometric trace. -/
def reparametrize (a : Arc) (R : ArcReparametrization) : Arc where
  toFun := fun t => a.toFun (R.toFun t)
  continuous_toFun := a.continuous_toFun.comp R.continuous_toFun
  injective_on_unit := by
    intro s hs t ht hst
    apply R.injectiveUnit hs ht
    exact a.injective_on_unit (R.mapsUnit hs) (R.mapsUnit ht) hst

@[simp] theorem reparametrize_apply (a : Arc) (R : ArcReparametrization) (t : ℝ) :
    (a.reparametrize R).toFun t = a.toFun (R.toFun t) := rfl

@[simp] theorem reparametrize_start (a : Arc) (R : ArcReparametrization) :
    (a.reparametrize R).start = a.start := by
  simp [Arc.start, R.map_zero]

@[simp] theorem reparametrize_finish (a : Arc) (R : ArcReparametrization) :
    (a.reparametrize R).finish = a.finish := by
  simp [Arc.finish, R.map_one]

/-- The geometric trace of an arc on its represented parameter interval. -/
def Trace (a : Arc) : Set Point :=
  {p | ∃ t, IsArcParam t ∧ a.toFun t = p}

/-- Reparameterization leaves the geometric trace unchanged. -/
theorem trace_reparametrize (a : Arc) (R : ArcReparametrization) :
    (a.reparametrize R).Trace = a.Trace := by
  ext p
  constructor
  · rintro ⟨t, ht, hpt⟩
    exact ⟨R.toFun t, R.mapsUnit ht, hpt⟩
  · rintro ⟨t, ht, hpt⟩
    obtain ⟨s, hs, hst⟩ := R.surjectiveUnit ht
    refine ⟨s, hs, ?_⟩
    change a.toFun (R.toFun s) = p
    rw [hst]
    exact hpt

end Arc

/-- An intersection event between a fixed reference arc (the cut) and
another arc.  The cut parameter is a common geometric coordinate for all
events on that same cut; the edge parameter is only a local coordinate on
the individual edge arc. -/
structure CutIntersectionEvent (cut edge : Arc) where
  cutParam : ℝ
  edgeParam : ℝ
  cutParam_interior : IsInteriorParam cutParam
  edgeParam_interior : IsInteriorParam edgeParam
  point_eq : cut.toFun cutParam = edge.toFun edgeParam

namespace CutIntersectionEvent

variable {cut edge other : Arc}

/-- The point of the event, expressed on the common cut. -/
def point (e : CutIntersectionEvent cut edge) : Point :=
  cut.toFun e.cutParam

/-- Events on the same cut that have the same geometric point have the same
cut coordinate, by injectivity of the cut arc. -/
theorem cutParam_eq_of_point_eq
    (e : CutIntersectionEvent cut edge)
    (f : CutIntersectionEvent cut other)
    (h : e.point = f.point) :
    e.cutParam = f.cutParam := by
  apply cut.param_eq_of_point_eq
  · exact interiorParam_mem e.cutParam_interior
  · exact interiorParam_mem f.cutParam_interior
  · exact h

/-- Transport a cut-intersection event across a reparameterization of the
edge arc.  The common cut coordinate and geometric intersection point stay
fixed; only the edge-local parameter is replaced. -/
noncomputable def reparametrizeEdge
    (e : CutIntersectionEvent cut edge) (R : ArcReparametrization) :
    CutIntersectionEvent cut (edge.reparametrize R) := by
  classical
  let hpre := R.surjectiveInterior e.edgeParam_interior
  let t := Classical.choose hpre
  have ht : IsInteriorParam t := (Classical.choose_spec hpre).1
  have hRt : R.toFun t = e.edgeParam := (Classical.choose_spec hpre).2
  refine ⟨e.cutParam, t, e.cutParam_interior, ht, ?_⟩
  change cut.toFun e.cutParam = edge.toFun (R.toFun t)
  rw [hRt]
  exact e.point_eq

@[simp] theorem reparametrizeEdge_cutParam
    (e : CutIntersectionEvent cut edge) (R : ArcReparametrization) :
    (e.reparametrizeEdge R).cutParam = e.cutParam := by
  simp [reparametrizeEdge]

@[simp] theorem reparametrizeEdge_point
    (e : CutIntersectionEvent cut edge) (R : ArcReparametrization) :
    (e.reparametrizeEdge R).point = e.point := by
  simp [point, reparametrizeEdge]

/-- For the cubic reparameterization, an event at edge parameter 1/64 can
be represented at edge parameter 1/4, with the cut coordinate unchanged. -/
def cubeTransport
    (e : CutIntersectionEvent cut edge)
    (h : e.edgeParam = (1 / 64 : ℝ)) :
    CutIntersectionEvent cut (edge.reparametrize ArcReparametrization.cube) :=
  ⟨e.cutParam, 1 / 4, e.cutParam_interior, by
    norm_num [IsInteriorParam], by
    calc
      cut.toFun e.cutParam = edge.toFun e.edgeParam := e.point_eq
      _ = edge.toFun ((1 / 4 : ℝ) * (1 / 4 : ℝ) * (1 / 4 : ℝ)) := by
        rw [h]
        norm_num⟩

@[simp] theorem cubeTransport_cutParam
    (e : CutIntersectionEvent cut edge)
    (h : e.edgeParam = (1 / 64 : ℝ)) :
    (e.cubeTransport h).cutParam = e.cutParam := by
  simp [cubeTransport]

@[simp] theorem cubeTransport_edgeParam
    (e : CutIntersectionEvent cut edge)
    (h : e.edgeParam = (1 / 64 : ℝ)) :
    (e.cubeTransport h).edgeParam = (1 / 4 : ℝ) := by
  simp [cubeTransport]

end CutIntersectionEvent

/-- Interior intersections are invariant under independent increasing
reparameterizations of the two arcs. -/
theorem interiorMeet_reparametrize_iff
    (a b : Arc) (R S : ArcReparametrization) :
    InteriorMeet (a.reparametrize R) (b.reparametrize S) ↔
      InteriorMeet a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hst⟩
    exact ⟨R.toFun s, S.toFun t, R.mapsInterior hs, S.mapsInterior ht, hst⟩
  · rintro ⟨s, t, hs, ht, hst⟩
    obtain ⟨s', hs', hss'⟩ := R.surjectiveInterior hs
    obtain ⟨t', ht', htt'⟩ := S.surjectiveInterior ht
    refine ⟨s', t', hs', ht', ?_⟩
    change a.toFun (R.toFun s') = b.toFun (S.toFun t')
    rw [hss', htt']
    exact hst

namespace Drawing

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}

/-- Independently reparameterize every drawn edge.  This changes no vertex,
edge trace, or incidence data. -/
def reparametrize (D : Drawing G) (R : Edge G → ArcReparametrization) :
    Drawing G where
  vertexPoint := D.vertexPoint
  vertexPoint_injective := D.vertexPoint_injective
  curve := fun e => (D.curve e).reparametrize (R e)
  curve_start := by
    intro e
    change (D.curve e).toFun ((R e).toFun 0) = D.vertexPoint e.source
    rw [(R e).map_zero]
    exact D.curve_start e
  curve_finish := by
    intro e
    change (D.curve e).toFun ((R e).toFun 1) = D.vertexPoint e.target
    rw [(R e).map_one]
    exact D.curve_finish e
  no_unrelated_vertex := by
    intro e v hsrc htgt t ht
    change (D.curve e).toFun ((R e).toFun t) ≠ D.vertexPoint v
    exact D.no_unrelated_vertex e v hsrc htgt ((R e).toFun t)
      ((R e).mapsInterior ht)

theorem crosses_reparametrize_iff (D : Drawing G)
    (R : Edge G → ArcReparametrization) (e f : Edge G) :
    (D.reparametrize R).Crosses e f ↔ D.Crosses e f := by
  constructor
  · rintro ⟨hne, hmeet⟩
    exact ⟨hne, (interiorMeet_reparametrize_iff
      (D.curve e) (D.curve f) (R e) (R f)).mp hmeet⟩
  · rintro ⟨hne, hmeet⟩
    exact ⟨hne, (interiorMeet_reparametrize_iff
      (D.curve e) (D.curve f) (R e) (R f)).mpr hmeet⟩

theorem isKQuasiplanar_reparametrize_iff (D : Drawing G)
    (R : Edge G → ArcReparametrization) (k : ℕ) :
    (D.reparametrize R).IsKQuasiplanar k ↔ D.IsKQuasiplanar k := by
  constructor
  · rintro ⟨hk, hQ⟩
    refine ⟨hk, ?_⟩
    intro hfamily
    apply hQ
    rcases hfamily with ⟨f, hinj, hcross⟩
    refine ⟨f, hinj, ?_⟩
    intro i j hij
    exact (D.crosses_reparametrize_iff R (f i) (f j)).mpr (hcross i j hij)
  · rintro ⟨hk, hQ⟩
    refine ⟨hk, ?_⟩
    intro hfamily
    apply hQ
    rcases hfamily with ⟨f, hinj, hcross⟩
    refine ⟨f, hinj, ?_⟩
    intro i j hij
    exact (D.crosses_reparametrize_iff R (f i) (f j)).mp (hcross i j hij)

end Drawing

/-- A point originally reached at parameter 1/64 is reached at parameter
1/4 after the cubic change of parameter. -/
@[simp] theorem cube_reparametrize_point (a : Arc) :
    (a.reparametrize ArcReparametrization.cube).toFun (1 / 4 : ℝ) =
      a.toFun (1 / 64 : ℝ) := by
  change a.toFun ((1 / 4 : ℝ) * (1 / 4 : ℝ) * (1 / 4 : ℝ)) =
    a.toFun (1 / 64 : ℝ)
  congr 1
  norm_num

/-- A warning theorem for future crossing-event constructions: even when two
arcs meet a fixed reference arc in a fixed order, the order of their own
parameter values can be reversed by independent reparameterization.  Hence
raw parameter values on different graph edges cannot define a geometric
second order. -/
theorem parameter_order_not_geometric_invariant
    (a b c : Arc) {u v : ℝ} (huv : u < v)
    (ha : a.toFun (1 / 64 : ℝ) = c.toFun u)
    (hb : b.toFun (1 / 64 : ℝ) = c.toFun v) :
    ∃ a₁ b₁ a₂ b₂ : Arc,
      a₁.Trace = a.Trace ∧ b₁.Trace = b.Trace ∧
      a₂.Trace = a.Trace ∧ b₂.Trace = b.Trace ∧
      a₁.toFun (1 / 4 : ℝ) = c.toFun u ∧
      b₁.toFun (1 / 64 : ℝ) = c.toFun v ∧
      a₂.toFun (1 / 64 : ℝ) = c.toFun u ∧
      b₂.toFun (1 / 4 : ℝ) = c.toFun v ∧
      u < v ∧ (1 / 64 : ℝ) < 1 / 4 := by
  let a₁ := a.reparametrize ArcReparametrization.cube
  let b₁ := b.reparametrize ArcReparametrization.identity
  let a₂ := a.reparametrize ArcReparametrization.identity
  let b₂ := b.reparametrize ArcReparametrization.cube
  refine ⟨a₁, b₁, a₂, b₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [a₁] using a.trace_reparametrize ArcReparametrization.cube
  · simpa [b₁] using b.trace_reparametrize ArcReparametrization.identity
  · simpa [a₂] using a.trace_reparametrize ArcReparametrization.identity
  · simpa [b₂] using b.trace_reparametrize ArcReparametrization.cube
  · change a.toFun (ArcReparametrization.cube.toFun (1 / 4 : ℝ)) = c.toFun u
    change a.toFun ((1 / 4 : ℝ) * (1 / 4 : ℝ) * (1 / 4 : ℝ)) = c.toFun u
    rw [show (1 / 4 : ℝ) * (1 / 4 : ℝ) * (1 / 4 : ℝ) = (1 / 64 : ℝ) by norm_num]
    exact ha
  · simpa [b₁, Arc.reparametrize, ArcReparametrization.identity] using hb
  · simpa [a₂, Arc.reparametrize, ArcReparametrization.identity] using ha
  · change b.toFun (ArcReparametrization.cube.toFun (1 / 4 : ℝ)) = c.toFun v
    change b.toFun ((1 / 4 : ℝ) * (1 / 4 : ℝ) * (1 / 4 : ℝ)) = c.toFun v
    rw [show (1 / 4 : ℝ) * (1 / 4 : ℝ) * (1 / 4 : ℝ) = (1 / 64 : ℝ) by norm_num]
    exact hb
  · exact huv
  · norm_num

end Topology
end PSS

module

public import PSS.Topology.ArcIntervalTransport
public import PSS.Topology.Reparametrization
public import PSS.Topology.Charging
public import Mathlib.Topology.DiscreteSubset

@[expose] public section

noncomputable section
namespace PSS.Topology

def ClosedCutPairs (cut a : Arc) : Set (ℝ × ℝ) :=
  (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) ∩
    {z | cut.toFun z.1 = a.toFun z.2}

theorem closedCutPairs_compact (cut a : Arc) :
    IsCompact (ClosedCutPairs cut a) := by
  apply (isCompact_Icc.prod isCompact_Icc).inter_right
  exact isClosed_eq (cut.continuous_toFun.comp continuous_fst)
    (a.continuous_toFun.comp continuous_snd)

/-- Discreteness of the entire closed-interval coincidence set suffices
for finiteness; discreteness of the interior events alone does not. -/
theorem closedCutPairs_finite (cut a : Arc)
    (h : IsDiscrete (ClosedCutPairs cut a)) :
    (ClosedCutPairs cut a).Finite :=
  (closedCutPairs_compact cut a).finite h

theorem CutIntersectionEvent.finite_of_closed_discrete (cut a : Arc)
    (h : IsDiscrete (ClosedCutPairs cut a)) :
    Finite (CutIntersectionEvent cut a) := by
  let F : CutIntersectionEvent cut a → ClosedCutPairs cut a :=
    fun e => ⟨(e.cutParam,e.edgeParam),
      ⟨⟨interiorParam_mem e.cutParam_interior, interiorParam_mem e.edgeParam_interior⟩,e.point_eq⟩⟩
  letI : Finite (ClosedCutPairs cut a) := (closedCutPairs_finite cut a h).to_subtype
  apply Finite.of_injective F
  intro e f he
  have hval := congrArg Subtype.val he
  have h₁ : e.cutParam = f.cutParam := congrArg Prod.fst hval
  have h₂ : e.edgeParam = f.edgeParam := congrArg Prod.snd hval
  cases e
  cases f
  simp_all

/-- Euler and edge-face incidence identities for a triangulated disk with
n triangular holes yield the resource counts used by the paper.
The geometric triangulation and the two identities are separate obligations. -/
theorem triangle_counts_of_incidence (n v e f : ℕ)
    (hv : v = 3*n+3)
    (hEuler : v+f+n = e+1)
    (hInc : 3*f+3*n+3 = 2*e) :
    e = 9*n+3 ∧ f = 5*n+1 := by
  omega

theorem oriented_resource_count_of_incidence (n v e f : ℕ)
    (hv : v = 3*n+3)
    (hEuler : v+f+n = e+1)
    (hInc : 3*f+3*n+3 = 2*e) :
    2*e+f = PaperResourceCount n := by
  obtain ⟨he,hf⟩ := triangle_counts_of_incidence n v e f hv hEuler hInc
  simp [he,hf,PaperResourceCount]

end PSS.Topology

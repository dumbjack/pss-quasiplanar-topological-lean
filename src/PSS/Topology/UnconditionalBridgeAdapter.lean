module

public import PSS.Topology.TopologicalTheorem11Assembly
public import PSS.Topology.MeshSideTrajectoryInstantiation
public import PSS.Topology.ActualSideOrderAgreement
public import PSS.Topology.PairResourcesAssembly
public import PSS.Topology.GlobalMeshCoverageAssembly

@[expose] public section

noncomputable section
namespace PSS.Topology

section GeneralInstantiation

variable {V : Type*} [LinearOrder V] [Fintype V]
variable {G : SimpleGraph V}

structure TopologicalDrawingInstantiation (D : Drawing G) (k : ℕ) where
  k_ge_two : 2 ≤ k
  quasiplanar : D.IsKQuasiplanar k
  M : Type*
  T : Type*
  E : (M × Fin 2) → Type*
  fintypeM : Fintype M
  fintypeT : Fintype T
  fintypeE : ∀ r, Fintype (E r)
  faceBundle : OrientedFacePairBundle D (M × Fin 2) T E
  traceData : ∀ e : Edge G, faceBundle.toPairResources.EventTraceData e
  card_M_le : @Fintype.card M fintypeM ≤ 9 * Fintype.card V + 3
  card_T_le : @Fintype.card T fintypeT ≤ 5 * Fintype.card V + 1

attribute [instance]
  TopologicalDrawingInstantiation.fintypeM
  TopologicalDrawingInstantiation.fintypeT
  TopologicalDrawingInstantiation.fintypeE

def TopologicalDrawingInstantiation.toCertificate
    {D : Drawing G} {k : ℕ} (inst : TopologicalDrawingInstantiation D k) :
    QuasiplanarTopologyCertificate D k where
  k_ge_two := inst.k_ge_two
  quasiplanar := inst.quasiplanar
  M := inst.M
  T := inst.T
  E := inst.E
  fintypeM := inst.fintypeM
  fintypeT := inst.fintypeT
  fintypeE := inst.fintypeE
  resources := inst.faceBundle.toPairResources
  traceData := inst.traceData
  card_M_le := inst.card_M_le
  card_T_le := inst.card_T_le

def TopologicalDrawingInstantiation.toPairResources
    {D : Drawing G} {k : ℕ} (inst : TopologicalDrawingInstantiation D k) :
    PairResources D (inst.M × Fin 2) inst.T inst.E :=
  inst.faceBundle.toPairResources

theorem topological_quasiplanar_180_k2_n_of_instantiation
    {D : Drawing G} {k : ℕ} (inst : TopologicalDrawingInstantiation D k)
    (hsimple : edgeCount G ≤ Fintype.card V * Fintype.card V) :
    edgeCount G ≤ 180 * k ^ 2 * Fintype.card V := by
  by_cases hle2 : Fintype.card V ≤ 2
  · exact edgeCount_le_180_k2_n_of_card_le_two inst.k_ge_two hle2 hsimple
  · exact topological_quasiplanar_edge_bound_of_certificate (by omega) inst.toCertificate

theorem topological_quasiplanar_180_k2_n_of_instantiation_pos
    {D : Drawing G} {k : ℕ} (inst : TopologicalDrawingInstantiation D k)
    (hpos : 1 ≤ Fintype.card V) :
    edgeCount G ≤ 180 * k ^ 2 * Fintype.card V :=
  topological_quasiplanar_edge_bound_of_certificate hpos inst.toCertificate

end GeneralInstantiation

section OuterTriangleAdapter

variable {V : Type*} [LinearOrder V] [Fintype V]
variable {G : SimpleGraph V}

theorem outer_triangle_tight_euler_bounds {n m t : ℕ}
    (hn : 3 ≤ n) (heuler : n + (t + 1) = m + 2) (hinc : 3 * (t + 1) ≤ 2 * m) :
    t ≤ 2 * n - 5 ∧ m ≤ 3 * n - 6 := by constructor <;> omega

theorem outer_triangle_linear_bounds {n m t : ℕ}
    (hn : 3 ≤ n) (heuler : n + (t + 1) = m + 2) (hinc : 3 * (t + 1) ≤ 2 * m) :
    m ≤ 9 * n + 3 ∧ t ≤ 5 * n + 1 := by
  have ⟨ht, hm⟩ := outer_triangle_tight_euler_bounds hn heuler hinc
  constructor <;> omega

structure OuterTriangleDrawingInstantiation (D : Drawing G) (k : ℕ) where
  k_ge_two : 2 ≤ k
  quasiplanar : D.IsKQuasiplanar k
  three_le_card_V : 3 ≤ Fintype.card V
  M : Type*
  T : Type*
  E : (M × Fin 2) → Type*
  fintypeM : Fintype M
  fintypeT : Fintype T
  fintypeE : ∀ r, Fintype (E r)
  mesh : TriangulatedSideMesh T M
  boundary_card_eq_three : 3 * (@Fintype.card T fintypeT + 1) ≤ 2 * @Fintype.card M fintypeM
  euler_outer_triangle :
    Fintype.card V + (@Fintype.card T fintypeT + 1) = @Fintype.card M fintypeM + 2
  faceBundle : OrientedFacePairBundle D (M × Fin 2) T E
  traceData : ∀ e : Edge G, faceBundle.toPairResources.EventTraceData e

attribute [instance]
  OuterTriangleDrawingInstantiation.fintypeM
  OuterTriangleDrawingInstantiation.fintypeT
  OuterTriangleDrawingInstantiation.fintypeE

theorem OuterTriangleDrawingInstantiation.card_M_le
    {D : Drawing G} {k : ℕ} (inst : OuterTriangleDrawingInstantiation D k) :
    Fintype.card inst.M ≤ 9 * Fintype.card V + 3 :=
  (outer_triangle_linear_bounds inst.three_le_card_V
    inst.euler_outer_triangle inst.boundary_card_eq_three).1

theorem OuterTriangleDrawingInstantiation.card_T_le
    {D : Drawing G} {k : ℕ} (inst : OuterTriangleDrawingInstantiation D k) :
    Fintype.card inst.T ≤ 5 * Fintype.card V + 1 :=
  (outer_triangle_linear_bounds inst.three_le_card_V
    inst.euler_outer_triangle inst.boundary_card_eq_three).2

def OuterTriangleDrawingInstantiation.toInstantiation
    {D : Drawing G} {k : ℕ} (inst : OuterTriangleDrawingInstantiation D k) :
    TopologicalDrawingInstantiation D k where
  k_ge_two := inst.k_ge_two
  quasiplanar := inst.quasiplanar
  M := inst.M
  T := inst.T
  E := inst.E
  fintypeM := inst.fintypeM
  fintypeT := inst.fintypeT
  fintypeE := inst.fintypeE
  faceBundle := inst.faceBundle
  traceData := inst.traceData
  card_M_le := inst.card_M_le
  card_T_le := inst.card_T_le

def OuterTriangleDrawingInstantiation.toCertificate
    {D : Drawing G} {k : ℕ} (inst : OuterTriangleDrawingInstantiation D k) :
    QuasiplanarTopologyCertificate D k :=
  inst.toInstantiation.toCertificate

theorem topological_quasiplanar_180_k2_n_of_outer_triangle
    {D : Drawing G} {k : ℕ} (inst : OuterTriangleDrawingInstantiation D k) :
    edgeCount G ≤ 180 * k ^ 2 * Fintype.card V :=
  topological_quasiplanar_edge_bound_of_certificate
    (by have := inst.three_le_card_V; omega) inst.toCertificate

theorem OuterTriangleDrawingInstantiation.tight_bounds
    {D : Drawing G} {k : ℕ} (inst : OuterTriangleDrawingInstantiation D k) :
    Fintype.card inst.T ≤ 2 * Fintype.card V - 5 ∧
      Fintype.card inst.M ≤ 3 * Fintype.card V - 6 :=
  outer_triangle_tight_euler_bounds inst.three_le_card_V
    inst.euler_outer_triangle inst.boundary_card_eq_three

end OuterTriangleAdapter

section ClosedTriangulationAdapter

variable {V : Type*} [LinearOrder V] [Fintype V]
variable {G : SimpleGraph V}

theorem closed_triangulation_tight_euler_bounds {n m t : ℕ}
    (hn : 3 ≤ n) (heuler : n + t = m + 2) (hinc : 3 * t = 2 * m) :
    t ≤ 2 * n - 4 ∧ m ≤ 3 * n - 6 := by constructor <;> omega

structure ClosedTriangulationDrawingInstantiation (D : Drawing G) (k : ℕ) where
  k_ge_two : 2 ≤ k
  quasiplanar : D.IsKQuasiplanar k
  three_le_card_V : 3 ≤ Fintype.card V
  M : Type*
  T : Type*
  E : (M × Fin 2) → Type*
  fintypeM : Fintype M
  fintypeT : Fintype T
  fintypeE : ∀ r, Fintype (E r)
  mesh : TriangulatedSideMesh T M
  euler_closed : Fintype.card V + @Fintype.card T fintypeT = @Fintype.card M fintypeM + 2
  faceBundle : OrientedFacePairBundle D (M × Fin 2) T E
  traceData : ∀ e : Edge G, faceBundle.toPairResources.EventTraceData e

attribute [instance]
  ClosedTriangulationDrawingInstantiation.fintypeM
  ClosedTriangulationDrawingInstantiation.fintypeT
  ClosedTriangulationDrawingInstantiation.fintypeE

def ClosedTriangulationDrawingInstantiation.toTightCertificate
    {D : Drawing G} {k : ℕ} (inst : ClosedTriangulationDrawingInstantiation D k) :
    TightTriangulationCertificate D k where
  k_ge_two := inst.k_ge_two
  quasiplanar := inst.quasiplanar
  hv := inst.three_le_card_V
  M := inst.M
  T := inst.T
  E := inst.E
  fintypeM := inst.fintypeM
  fintypeT := inst.fintypeT
  fintypeE := inst.fintypeE
  resources := inst.faceBundle.toPairResources
  traceData := inst.traceData
  hEuler := inst.euler_closed
  bd := inst.mesh.bd
  bd_inj := inst.mesh.hbd

theorem topological_quasiplanar_180_k2_n_of_closed_triangulation
    {D : Drawing G} {k : ℕ} (inst : ClosedTriangulationDrawingInstantiation D k) :
    edgeCount G ≤ 180 * k ^ 2 * Fintype.card V :=
  topological_quasiplanar_edge_bound_of_tight_certificate inst.toTightCertificate

end ClosedTriangulationAdapter

section SpecializationsAndMonotonicity

variable {V : Type*} [LinearOrder V] [Fintype V]
variable {G : SimpleGraph V}

theorem edgeCount_le_180_k2_n_mono {k k' n : ℕ}
    (hkk' : k ≤ k') (hbound : edgeCount G ≤ 180 * k ^ 2 * n) :
    edgeCount G ≤ 180 * k' ^ 2 * n := by
  have hpow : k ^ 2 ≤ k' ^ 2 := Nat.pow_le_pow_left hkk' 2
  exact hbound.trans (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 180 hpow))

theorem topological_quasiplanar_k2_720_n {D : Drawing G}
    (inst : TopologicalDrawingInstantiation D 2)
    (hsimple : edgeCount G ≤ Fintype.card V * Fintype.card V) :
    edgeCount G ≤ 720 * Fintype.card V := by
  simpa using topological_quasiplanar_180_k2_n_of_instantiation inst hsimple

theorem topological_quasiplanar_k3_1620_n {D : Drawing G}
    (inst : TopologicalDrawingInstantiation D 3)
    (hsimple : edgeCount G ≤ Fintype.card V * Fintype.card V) :
    edgeCount G ≤ 1620 * Fintype.card V := by
  simpa using topological_quasiplanar_180_k2_n_of_instantiation inst hsimple

theorem topological_quasiplanar_k4_2880_n {D : Drawing G}
    (inst : TopologicalDrawingInstantiation D 4)
    (hsimple : edgeCount G ≤ Fintype.card V * Fintype.card V) :
    edgeCount G ≤ 2880 * Fintype.card V := by
  simpa using topological_quasiplanar_180_k2_n_of_instantiation inst hsimple

theorem topological_quasiplanar_k5_4500_n {D : Drawing G}
    (inst : TopologicalDrawingInstantiation D 5)
    (hsimple : edgeCount G ≤ Fintype.card V * Fintype.card V) :
    edgeCount G ≤ 4500 * Fintype.card V := by
  simpa using topological_quasiplanar_180_k2_n_of_instantiation inst hsimple

theorem topological_quasiplanar_closed_k2_720_n {D : Drawing G}
    (inst : ClosedTriangulationDrawingInstantiation D 2) :
    edgeCount G ≤ 720 * Fintype.card V := by
  simpa using topological_quasiplanar_180_k2_n_of_closed_triangulation inst

theorem topological_quasiplanar_outer_triangle_k2_720_n {D : Drawing G}
    (inst : OuterTriangleDrawingInstantiation D 2) :
    edgeCount G ≤ 720 * Fintype.card V := by
  simpa using topological_quasiplanar_180_k2_n_of_outer_triangle inst

end SpecializationsAndMonotonicity

end PSS.Topology

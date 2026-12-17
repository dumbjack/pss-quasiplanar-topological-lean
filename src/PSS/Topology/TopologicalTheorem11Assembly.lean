module

public import PSS.Topology.EulerResourceBounds
public import PSS.Topology.TraceConstruction
public import PSS.Topology.OrientedSideSystemBridge
public import PSS.Topology.EmptyTriangleCoverage
public import PSS.Topology.TriangleDivergenceUnified

@[expose] public section

noncomputable section
namespace PSS.Topology

structure QuasiplanarTopologyCertificate
    {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} (D : Drawing G) (k : ℕ) where
  k_ge_two : 2 ≤ k
  quasiplanar : D.IsKQuasiplanar k
  M : Type*
  T : Type*
  E : (M × Fin 2) → Type*
  fintypeM : Fintype M
  fintypeT : Fintype T
  fintypeE : ∀ r, Fintype (E r)
  resources : PairResources D (M × Fin 2) T E
  traceData : ∀ e : Edge G, resources.EventTraceData e
  card_M_le : Fintype.card M ≤ 9 * Fintype.card V + 3
  card_T_le : Fintype.card T ≤ 5 * Fintype.card V + 1

theorem edgeCount_le_180_k2_n_of_card_le_two
    {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k)
    (hsmall : Fintype.card V ≤ 2)
    (hedge_le : edgeCount G ≤ Fintype.card V * Fintype.card V) :
    edgeCount G ≤ 180 * k ^ 2 * Fintype.card V := by
  have hk2 : 4 ≤ k ^ 2 := by nlinarith
  have h1 : Fintype.card V * Fintype.card V ≤ 2 * Fintype.card V :=
    Nat.mul_le_mul_right _ hsmall
  have h2 : 2 * Fintype.card V ≤ 180 * k ^ 2 * Fintype.card V :=
    Nat.mul_le_mul_right _ (by omega)
  exact le_trans hedge_le (le_trans h1 h2)

theorem topological_quasiplanar_edge_bound_of_certificate
    {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} {D : Drawing G} {k : ℕ}
    (hn : 1 ≤ Fintype.card V)
    (cert : QuasiplanarTopologyCertificate D k) :
    edgeCount G ≤ 180 * k ^ 2 * Fintype.card V := by
  letI := cert.fintypeM
  letI := cert.fintypeT
  letI := cert.fintypeE
  exact paper_edge_bound_from_euler_resources
    cert.resources k cert.k_ge_two cert.quasiplanar
    (fun e => (cert.traceData e).toTrace)
    hn cert.card_M_le cert.card_T_le

theorem topological_3_quasiplanar_edge_bound
    {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} {D : Drawing G}
    (hn : 1 ≤ Fintype.card V)
    (cert : QuasiplanarTopologyCertificate D 3) :
    edgeCount G ≤ 1620 * Fintype.card V := by
  simpa using topological_quasiplanar_edge_bound_of_certificate hn cert

theorem topological_4_quasiplanar_edge_bound
    {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} {D : Drawing G}
    (hn : 1 ≤ Fintype.card V)
    (cert : QuasiplanarTopologyCertificate D 4) :
    edgeCount G ≤ 2880 * Fintype.card V := by
  simpa using topological_quasiplanar_edge_bound_of_certificate hn cert

structure TightTriangulationCertificate
    {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} (D : Drawing G) (k : ℕ) where
  k_ge_two : 2 ≤ k
  quasiplanar : D.IsKQuasiplanar k
  hv : 3 ≤ Fintype.card V
  M : Type*
  T : Type*
  E : (M × Fin 2) → Type*
  fintypeM : Fintype M
  fintypeT : Fintype T
  fintypeE : ∀ r, Fintype (E r)
  resources : PairResources D (M × Fin 2) T E
  traceData : ∀ e : Edge G, resources.EventTraceData e
  hEuler : Fintype.card V + Fintype.card T = Fintype.card M + 2
  bd : T → Fin 3 → M × Fin 2
  bd_inj : Function.Injective (fun p : T × Fin 3 => bd p.1 p.2)

theorem topological_quasiplanar_edge_bound_of_tight_certificate
    {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} {D : Drawing G} {k : ℕ}
    (cert : TightTriangulationCertificate D k) :
    edgeCount G ≤ 180 * k ^ 2 * Fintype.card V := by
  letI := cert.fintypeM
  letI := cert.fintypeT
  letI := cert.fintypeE
  have hInc : 3 * Fintype.card cert.T ≤ 2 * Fintype.card cert.M :=
    three_mul_face_card_le_two_mul_edge_card cert.bd cert.bd_inj
  have hR_le : Fintype.card (cert.M × Fin 2) ≤ 2 * Fintype.card cert.M := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_comm]
  exact paper_edge_bound_from_tight_triangulation
    cert.resources k cert.k_ge_two cert.quasiplanar
    (fun e => (cert.traceData e).toTrace)
    (Fintype.card cert.M) cert.hv cert.hEuler hInc hR_le

theorem tight_charging_bound_le_18_k2_n
    {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (k - 1) * (6 * n - 12) + 6 * k ^ 2 * (2 * n - 4) ≤ 18 * k ^ 2 * n := by
  have hk_sq : k ≤ k ^ 2 := by nlinarith
  have h1 : (k - 1) * (6 * n - 12) ≤ k * (6 * n) :=
    Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le (6 * n) 12)
  have h2 : k * (6 * n) ≤ k ^ 2 * (6 * n) :=
    Nat.mul_le_mul_right (6 * n) hk_sq
  have h3 : 6 * k ^ 2 * (2 * n - 4) ≤ 6 * k ^ 2 * (2 * n) :=
    Nat.mul_le_mul_left (6 * k ^ 2) (Nat.sub_le (2 * n) 4)
  nlinarith

theorem euler_tight_resource_charging_le_18_k2_n
    {e f n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (he : e ≤ 3 * n - 6) (hf : f ≤ 2 * n - 4) :
    (k - 1) * (2 * e) + 6 * k ^ 2 * f ≤ 18 * k ^ 2 * n := by
  have he2 : 2 * e ≤ 6 * n - 12 := by omega
  exact le_trans
    (Nat.add_le_add (Nat.mul_le_mul_left (k - 1) he2) (Nat.mul_le_mul_left (6 * k ^ 2) hf))
    (tight_charging_bound_le_18_k2_n hn hk)

theorem tight_charging_bound_ten_times_better
    {e f n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (he : e ≤ 3 * n - 6) (hf : f ≤ 2 * n - 4) :
    10 * ((k - 1) * (2 * e) + 6 * k ^ 2 * f) ≤ 180 * k ^ 2 * n := by
  have h := euler_tight_resource_charging_le_18_k2_n hn hk he hf
  calc
    10 * ((k - 1) * (2 * e) + 6 * k ^ 2 * f) ≤ 10 * (18 * k ^ 2 * n) := Nat.mul_le_mul_left 10 h
    _ = 180 * k ^ 2 * n := by ring

theorem relaxed_euler_resource_charging_le_60_k2_n
    {M T n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hM : M ≤ 9 * n + 3) (hT : T ≤ 5 * n + 1) :
    (k - 1) * (2 * M) + 6 * k ^ 2 * T ≤ 60 * k ^ 2 * n := by
  have hk_sq : k ≤ k ^ 2 := by nlinarith
  have hM' : 2 * M ≤ 24 * n := by omega
  have hT' : T ≤ 6 * n := by omega
  have h1 : (k - 1) * (2 * M) ≤ k * (24 * n) := Nat.mul_le_mul (Nat.sub_le k 1) hM'
  have h2 : k * (24 * n) ≤ k ^ 2 * (24 * n) := Nat.mul_le_mul_right (24 * n) hk_sq
  have h3 : 6 * k ^ 2 * T ≤ 6 * k ^ 2 * (6 * n) := Nat.mul_le_mul_left (6 * k ^ 2) hT'
  nlinarith

end PSS.Topology

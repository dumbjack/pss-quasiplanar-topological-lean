module

public import PSS.Topology.GlobalTraceCharging
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace PSS.Topology

/-- 无截断减法形式的 Euler 面数与边数上界：
若 `v + f = e + 2` 且 `3 * f ≤ 2 * e`，则 `f + 4 ≤ 2 * v` 且 `e + 6 ≤ 3 * v`。 -/
theorem euler_face_bound {v e f : ℕ}
    (hEuler : v + f = e + 2) (hInc : 3 * f ≤ 2 * e) :
    f + 4 ≤ 2 * v ∧ e + 6 ≤ 3 * v := by
  omega

/-- 当 `3 ≤ v` 时，由 Euler 公式与面-边关联双计数导出经典的 `e ≤ 3v - 6` 与 `f ≤ 2v - 4`。 -/
theorem euler_edge_bound {v e f : ℕ}
    (hv : 3 ≤ v) (hEuler : v + f = e + 2) (hInc : 3 * f ≤ 2 * e) :
    e ≤ 3 * v - 6 ∧ f ≤ 2 * v - 4 := by
  omega

/-- 由无向边数上界 `e ≤ 3v - 6` 导出定向侧数（`r = 2 * e`）的精确与松弛上界。 -/
theorem orientedSide_bound_from_euler {v e r : ℕ}
    (hr : r = 2 * e) (he : e ≤ 3 * v - 6) :
    r ≤ 2 * (3 * v - 6) ∧ r ≤ 2 * (9 * v + 3) := by
  omega

/-- 若角点数 `c ≤ 3n + 1` 且无向边数 `e ≤ 3c`，则有向边数 `2e ≤ 2(9n + 3)`。 -/
theorem resource_side_bound_of_subdivision {n c e : ℕ}
    (hc : c ≤ 3 * n + 1) (he : e ≤ 3 * c) :
    2 * e ≤ 2 * (9 * n + 3) := by
  omega

/-- 细分面数界：若 `c ≤ 3n + 1`、`f ≤ 2c` 且 `t ≤ 5n + 1`，则 `f ≤ 6n + 2` 且 `t ≤ 5n + 1`。 -/
theorem resource_face_bound_of_subdivision {n c f t : ℕ}
    (hc : c ≤ 3 * n + 1) (hf : f ≤ 2 * c) (ht : t ≤ 5 * n + 1) :
    f ≤ 6 * n + 2 ∧ t ≤ 5 * n + 1 := by
  omega

/-- 面数分解界：若内部面 `f_int ≤ 2n`、附加面 `f_ext ≤ 3n + 1` 且 `t ≤ f_int + f_ext`，则 `t ≤ 5n + 1`。 -/
theorem resource_face_bound_of_decomposition {n f_int f_ext t : ℕ}
    (h_int : f_int ≤ 2 * n) (h_ext : f_ext ≤ 3 * n + 1)
    (ht : t ≤ f_int + f_ext) :
    t ≤ 5 * n + 1 := by
  omega

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V} {D : Drawing G}

/-- 将定向边资源写成 `M × Fin 2`（双倍有向侧）时，只需提供无向边上界
`hM : Fintype.card M ≤ 9 * Fintype.card V + 3` 与面数上界 `hT`。 -/
theorem paper_edge_bound_from_euler_resources
    {M T : Type*} [Fintype M] [Fintype T] {E : (M × Fin 2) → Type*}
    [∀ r, Fintype (E r)]
    (P : PairResources D (M × Fin 2) T E) (k : ℕ) (hk : 2 ≤ k)
    (hQ : D.IsKQuasiplanar k)
    (W : ∀ a : Edge G, P.Trace a)
    (hn : 1 ≤ Fintype.card V)
    (hM : Fintype.card M ≤ 9 * Fintype.card V + 3)
    (hT : Fintype.card T ≤ 5 * Fintype.card V + 1) :
    edgeCount G ≤ 180 * k ^ 2 * Fintype.card V := by
  have hR : Fintype.card (M × Fin 2) ≤ 2 * (9 * Fintype.card V + 3) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    omega
  exact edge_bound_of_triangulation_traces P k hk hQ W hn hR hT

/-- 直接由紧三角剖分的 Euler 公式与面-边关联双计数推出 `edgeCount G ≤ 180 * k^2 * Fintype.card V`。 -/
theorem paper_edge_bound_from_tight_triangulation
    {R T : Type*} [Fintype R] [Fintype T] {E : R → Type*}
    [∀ r, Fintype (E r)]
    (P : PairResources D R T E) (k : ℕ) (hk : 2 ≤ k)
    (hQ : D.IsKQuasiplanar k)
    (W : ∀ a : Edge G, P.Trace a)
    (m : ℕ)
    (hv : 3 ≤ Fintype.card V)
    (hEuler : Fintype.card V + Fintype.card T = m + 2)
    (hInc : 3 * Fintype.card T ≤ 2 * m)
    (hR_le : Fintype.card R ≤ 2 * m) :
    edgeCount G ≤ 180 * k ^ 2 * Fintype.card V := by
  have hn : 1 ≤ Fintype.card V := by omega
  have hFE := euler_face_bound hEuler hInc
  have hR : Fintype.card R ≤ 2 * (9 * Fintype.card V + 3) := by omega
  have hT : Fintype.card T ≤ 5 * Fintype.card V + 1 := by omega
  exact edge_bound_of_triangulation_traces P k hk hQ W hn hR hT

end PSS.Topology

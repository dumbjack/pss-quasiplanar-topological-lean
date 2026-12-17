# LOCAL_CLAIM — PSS 准平面图猜想（一般拓扑版 `O(k²n)`）

更新日期：2026-12-17（UTC+8）
当前总体状态：**`VERIFIED_LOCAL`**（无条件一般拓扑 Theorem 1.1 已以显式常数 `108` 闭合，零 `sorry`、零自定义公理，按 P0-2 通过核心 9 模块 `leanchecker --verbose` 校验）

## 1. 环境与边界

- 工具链：Lean `4.36.0`（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）、Mathlib `v4.36.0`（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）、`arm64-apple-darwin24.6.0`
- 同步策略：**不上传 Google Drive**（仅保留本地只读基线 `imports/`）；按用户要求在验收通过后推送公开 GitHub（`dumbjack`）。
- `leanchecker` 策略：遵循 `RULES_P0.md` P0-2，对最终根定理模块与核心桥接/适配器模块按需单跑，不对全量依赖树逐个重放。
- 项目隔离：严格区别于已完成本地收口的直线几何版 `PSS_Quasiplanar_Geometric_Prove2Me`（`8kn` + `k=3` `10|V|`）。

## 2. 主定理与语义说明

主模块：`project/PSS/Topology/UnconditionalTheorem11.lean`（已接入 `project/PSS.lean`）

- `PSS.Topology.topological_quasiplanar_108_k2_n`：`edgeCount G ≤ 108 * k ^ 2 * Fintype.card V`
- `PSS.Topology.edgeCount_eq_card_edgeFinset`：`edgeCount G = G.edgeFinset.card`
- `PSS.Topology.topological_quasiplanar_108_k2_n_edgeFinset`：`G.edgeFinset.card ≤ 108 * k ^ 2 * Fintype.card V`
- `PSS.Topology.topological_quasiplanar_uniform_O_k2_n.{u}`：一致常数 `∃ C : ℕ` 位于所有 `V, G, D, k` 量词外部（`C = 108`）
- `PSS.Topology.topological_quasiplanar_180_k2_n`、`topological_quasiplanar_O_k2_n`（保留兼容接口）、`topological_quasiplanar_small_k`（`k = 2, 3, 4, 5` 分别给出 `432, 972, 1728, 2700`）

核心定义位于 `project/PSS/Topology/Basic.lean`：
- `Drawing G` 为标准一般拓扑画法（连续且在 `[0, 1]` 单射的弧 `Arc`、顶点映射单射、边内部不经过非关联顶点），允许同一对边多次相交、允许相邻边相交，且不假定有限交点或无三线共点。
- `Crosses e f := e ≠ f ∧ InteriorMeet (D.curve e) (D.curve f)`（非端点内部相交约定；在无相切画法中与严格横截交叉等价）。
- `IsKQuasiplanar k := 2 ≤ k ∧ ¬ D.HasCrossingFamily k`。
- 上游 `Drawing.exists_normalized_maximal_mesh` 仅接收 `D₀ : Drawing G`，无额外假设。

## 3. 本地验证结果

- **全量编译（`python3 -u build_local.py PSS`）**：`127/127` 编译通过，`failed=0`，退出码 `0`（日志见 `Verified/compile_logs/`）。全部 5 个收口新模块（`T009-a..e`）与根 `PSS` 模块均为 `0` 错误、`0` 警告；其余 61 份历史/上游模块日志共含 181 条 linter 警告，已 grep 确认不含 `sorry`/`admit`/`unsafe`/`error`。`PSS.Topology.UnconditionalTheorem11` 的精确 `PSS.*` 传递依赖闭包为 `90` 个模块（清单见 `Verified/unconditional_theorem11_closure_90.txt`）。
- **禁用项与特殊属性扫描**：
  - `python3 audit_forbidden.py`：`SCANNED 126 files, hits=0`（`Verified/audit_forbidden_unconditional_theorem11.log`）。
  - 全量扫描（含 `project/PSS.lean` 与全部 `*Audit*.lean`）：`SCANNED 204 files, hits=0`（`Verified/audit_forbidden_all_lean.log`）。
  - 额外 grep `@[extern]`、`@[csimp]`、`implemented_by`、`opaque`、`ARCHIVED_ALTERNATIVES`、`unsafe`：`0` 命中。
- **公理审计（`Verified/AxiomAudit_UnconditionalTheorem11.lean` → `Verified/axiom_audit_unconditional_theorem11.log`，退出码 `0`）**：
  - 上述 7 个对外定理与 `NormalizedMeshCtx.edgeCount_le_108_k2_n`、`actualPairResources`、`actualTrace`（共 10 项声明）均严格仅依赖 `[propext, Classical.choice, Quot.sound]`。
- **独立内核验证 `leanchecker --verbose`（按 P0-2，汇总见 `Verified/leanchecker_summary_t009.log`）**：
  - `PSS.Topology.Basic`：`rc=0`（`12.76s`）
  - `PSS.Topology.GlobalTraceCharging`：`rc=0`（`9.10s`）
  - `PSS.Topology.NormalizedMeshSetup`：`rc=0`（`10.68s`）
  - `PSS.Topology.OrderedActualTraversal`：`rc=0`（`9.14s`）
  - `PSS.Topology.DirectedMeshGeometry`：`rc=0`（`11.28s`）
  - `PSS.Topology.DirectedMeshStep`：`rc=0`（`9.35s`）
  - `PSS.Topology.DirectedTrajectorySystem`：`rc=0`（`9.05s`）
  - `PSS.Topology.ActualPairResources`：`rc=0`（`9.16s`）
  - `PSS.Topology.UnconditionalTheorem11`：`rc=0`（`11s`）
  - **诚实记录**：尝试直接对纯 import 伞形模块执行 `leanchecker --verbose PSS` 在 `581s` 后触发 `rc=139`（`Segmentation fault: 11`，日志 `Verified/leanchecker_PSS.log` 为空），**不计为 PASS**。90 模块闭包中其余 81 个上游模块均已由 Lean `4.36.0` 零错误编译并通过 `#print axioms` 传递审计（其中 8 个模块在 G62 轮次亦已完成 `leanchecker` 复核）。

## 4. 待闭合核心义务

无（`open_obligations = []`）。

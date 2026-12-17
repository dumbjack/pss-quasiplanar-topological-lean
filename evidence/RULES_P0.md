# 项目 P0 规则（PSS_Quasiplanar_Topological_Local）

最后更新：2026-12-17（UTC+8）
来源依据：Google Drive `PSS_Quasiplanar_Topological/00_项目固定规则与轮次验收规范` + 用户本地工作与按需 `leanchecker` 指令。

## P0-1：数学目标与项目边界

- 唯一目标：PSS 准平面图猜想**一般拓扑版本**（`O(k²n)`，`arXiv:2611.21416` Theorem 1.1）的 Lean 4 无条件形式化。
- 严格区分直线几何图（已完成本地收口的 `PSS_Quasiplanar_Geometric_Prove2Me`，`8kn` + `k=3` `10|V|`）与一般拓扑图；**禁止**混用目录、Claim 或将几何版结论冒充拓扑版。
- 固定环境：Lean `4.36.0`（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）、Mathlib `v4.36.0`（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）。不随意升级或修改共享依赖。
- 严格遵循原论文语义：不得擅自增强假设、弱化结论或用有限枚举/自定义公理替代一般证明。条件性结论必须显式标注前提与未解决依赖。

## P0-2：`leanchecker` 按需运行（不对每个模块全量跑）

- **日常/中间模块门禁**：仅要求以下三项通过即可标记为本地编译/验证推进：
  1. 隔离编译 `0` 错误（记录警告数与退出码）。
  2. 禁用词扫描 `0` 命中（剥离注释与字符串后检查 `sorry`、`admit`、`sorryAx`、`native_decide`、`trustCompiler`、`implemented_by`、`unsafe`、自定义 `axiom`）。
  3. `#print axioms` 审计仅依赖 `[propext, Classical.choice, Quot.sound]`。
- **`leanchecker` 适用范围**（按需单跑）：
  - 最终根定理模块 / 本地 Claim 收口前。
  - 新增或修改核心桥接/适配器模块时按需单跑，不对全量依赖树逐个重放。
  - 超时或资源被杀（如 exit `-9`）不得记为 PASS。

## P0-3：本地优先与诚实状态

- **不上传 Google Drive**：仅从云盘拉取已有成果作为本地只读基线，所有新增代码、日志、审计与 Claim 均保存在本地工作区。
- 不覆盖或删除 `imports/` 中的原始 Drive ZIP 快照；`project/ARCHIVED_ALTERNATIVES/` 仅作历史保留，禁止与 `PSS/Topology/*Lite.lean` 同时导入。
- 状态严格使用：`PLAN` / `IN_PROGRESS` / `PARTIAL` / `BLOCKED` / `VERIFIED_LOCAL`。局部引理完成不得标记为一般拓扑 Theorem 1.1 完成。

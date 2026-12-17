# 任务清单（PSS_Quasiplanar_Topological_Local）

状态图例：`DONE`（已本地编译验证）/ `PARTIAL`（局部完成、含条件前提）/ `IN_PROGRESS` / `TODO`

| 任务ID | 模块/目标 | 状态 | 说明 |
| --- | --- | --- | --- |
| INIT-01 | 拉取云盘 `G62` + `G63_F05..F09` 并重建本地源码树 | DONE | 保存在 `imports/` 与 `project/`，未修改云盘 |
| INIT-02 | 参考 Prove2Me 初始化 `RULES_P0.md`、`build_local.py`、`audit_forbidden.py`、`Blueprint/ROADMAP.md`、`Claim.json`、`LOCAL_CLAIM.md` | DONE | 已完成，`PSS` 93/93 本地零错误编译，禁用词扫描 0 命中 |
| G63-F01..F09 | 三角楔形交叉、真实间隙事件、边对归一化、`TriangleGapIndex`、`OrientedSideSystemFamily` 接口 | DONE | 已由 `T009-a..e` 闭合；基线模块均通过编译与标准公理审计 |
| T004-F10 | 轨迹字典序交叉引理 `TrajectoryCrossingOrder`（抽象 `TwoSidedTrajectorySystem` → `TwoOrderCrossingSystem`） | DONE | 已本地编译验证，`hits=0`，仅标准公理；待与真实网格 `MeshSideEvent` 绑定 |
| T004-F11 | 证明 `TrajectoryPairOrder`（延续保序 `rightRank_iff`/`leftRank_iff` 与 Lemma 2.6 `PaperPairCondition` 两情形） | DONE | 已本地编译验证，`hits=0`，仅标准公理；待实例化到真实网格面边对 |
| T004-F12 | 三角分歧交叉 `TriangleDivergenceCrossing`（情形 `(2,0)`、`(2,1)`、`(1,0)`） | DONE | 已本地编译验证（`96/96`），`hits=0`，仅标准公理 |
| T004-F13 | 补齐同侧分歧 `(0,0)`、`(2,2)`（`TriangleDivergenceAll`） | DONE | 已本地编译验证（`97/97`），`hits=0`，仅标准公理；5 类 `Divergence` 几何交叉全部闭合 |
| T004-F14a | 统一 5 类 `Divergence` 入口（`TriangleDivergenceUnified`） | DONE | 并行 agent 产出并本地验证，`hits=0`，仅标准公理 |
| T004-F14b | `OrientedTrajectorySystemFamily` → `OrientedSideSystemFamily` 桥接（`OrientedSideSystemBridge`） | DONE | 并行 agent 产出并本地验证，`hits=0`，仅标准公理 |
| T004-F14c | `MeshSideTrajectoryInstantiation`（`StepRule`、`traceFromStep_compatible`、`mkOrientedSideSystemFamily`） | DONE | 第二批并行验证，`hits=0`，仅标准公理 |
| T004-F14d | `ActualSideOrderAgreement`（`dirSubset_paperPairCondition`、`rankOfKey_lt_iff_of_takesDir_equiv`、`triangle_six_pairs_paperPairCondition`） | DONE | 第二批并行验证，`hits=0`，仅标准公理 |
| T004-F15b | `PairResourcesAssembly`（`trianglePairIndexEquiv`、`OrientedFacePairBundle`、`ValidEventChain`） | DONE | 第二批并行验证，`hits=0`，仅标准公理 |
| T002b | `GlobalMeshCoverageAssembly`（`TriangulatedSideMesh`、边界双计数、闭/外三角形 Euler 界） | DONE | 第二批并行验证，`hits=0`，仅标准公理 |
| T005 | `TopologicalTheorem11Assembly`（`QuasiplanarTopologyCertificate`、`TightTriangulationCertificate`、18k²n / 60k²n / 180k²n 界） | DONE | 第二批并行验证，`hits=0`，仅标准公理 |
| T004-F15 | `TraceConstruction`（`mkTraceFromEvents` / `EventTraceData` / `edge_bound_of_eventTraces`） | DONE | 并行 agent 产出并本地验证，`hits=0`，仅标准公理 |
| T002 | `EmptyTriangleCoverage`（有向边翻转对合、双计数、连通覆盖引理） | DONE | 并行 agent 产出并本地验证，`hits=0`，仅标准公理 |
| T003 | `EulerResourceBounds`（Euler 无截断算术界与 `edge_bound_of_triangulation_traces` 封装） | DONE | 并行 agent 产出并本地验证，`hits=0`，仅标准公理 |
| T006-a | `ConcreteTrajectoryStep`（`mkThresholdStepRule_stepCompatible`、`TerminatesWithin`、`ThresholdTrajectoryBundle`） | DONE | 第三批并行验证，`hits=0`，仅标准公理 |
| T006-b | `ActualPassagePairBundle`（`DirectionPartition` 唯一分割秩、`FaceSixPairSpec`、`switch_count_le_one_of_paperPairCondition`） | DONE | 第三批并行验证，`hits=0`，仅标准公理 |
| T006-c | `ConcreteEventTraceAssembly`（`LabelChain`、`pigeonhole_edge_bound`、`EventChainWitnessSystem`） | DONE | 第三批并行验证，`hits=0`，仅标准公理 |
| T006-d | `MeshEulerInstantiation`（`MeshResourceBudget`、任意 $b \ge 3$ 广义 Euler 界、`SubdividedTriangulation`） | DONE | 第三批并行验证，`hits=0`，仅标准公理 |
| T006-e | `UnconditionalBridgeAdapter`（`TopologicalDrawingInstantiation`、`OuterTriangle`、`ClosedTriangulation` 与 $k=2..5$ 特化） | DONE | 第三批并行验证，`hits=0`，仅标准公理 |
| T007-a | `GenericTrajectoryGlue`（`OrientedSideThresholdFamily`、`SideReversalData`、`toGenericOrientedSideSystemFamily`） | DONE | 第四批并行验证，`hits=0`，仅标准公理 |
| T007-b | `ActualFaceSixPairBridge`（`mkOrientedFacePairBundle_from_ordered`、`MultiFaceSixPairFamily`、总通道对称性与保序） | DONE | 第四批并行验证，`hits=0`，仅标准公理 |
| T007-c | `GenericEventChainGlue`（`PairResourcesChainAdapter`、`edge_card_le_60_k_sq_n`、`edge_card_le_180_k_sq_n`） | DONE | 第四批并行验证，`hits=0`，仅标准公理 |
| T007-d | `GenericMeshBudgetGlue`（`CornerBudgetCertificate`、平面 Euler 显式收费界、`corner_vs_euler_ratio`） | DONE | 第四批并行验证，`hits=0`，仅标准公理 |
| T007-e | `Theorem11MasterPipeline`（`SubdividedDrawingInstantiation`、`AnyTriangulatedInstantiation`、`OpenGeometricObligations`） | DONE | 第四批并行验证，`hits=0`，仅标准公理 |
| T008-a | `CornerBudgetConstruction`（`PlanarOuterFaceSpec`、边界增删/耳裁剪/顶点分裂不变性、`CornerBudgetCertificate` 构造） | DONE | 第五批并行验证，`hits=0`，仅标准公理 |
| T008-b | `ConcreteThresholdRealization`（`idStep`/`affineStep`/`terminalStep`、递减秩有限 fuel 终止、`SideReversalData`） | DONE | 第五批并行验证，`hits=0`，仅标准公理 |
| T008-c | `ConcreteSixPairConstruction`（阈值/严格阈值/单调布尔 `DirectionPartition`、`ofUniformThreshold` 与切换界） | DONE | 第五批并行验证，`hits=0`，仅标准公理 |
| T008-d | `ConcreteChainConstruction`（`ofFin` 链构造、`LabelChain` 互转、`ConcreteChainSpec`） | DONE | 第五批并行验证，`hits=0`，仅标准公理 |
| T008-e | `ObligationsReductionPipeline`（`GeometricSubObligations` / `OpenSubObligations` 拆解、单调性与 `k=2..5` 推论） | DONE | 第五批并行验证，`hits=0`，仅标准公理 |
| T009-a | `DirectedMeshGeometry`（`NormalizedMeshCtx`、`DSide`、`meshFaces`、`leftCorner` 与线性资源上界） | DONE | 第六批并行产出并清理未使用 `try`，0 警告，`hits=0`，`leanchecker rc=0`（11.28s） |
| T009-b | `DirectedMeshStep`（`CrossesPos`/`CrossesNeg`、`goingFwd` 与横截穿越单步） | DONE | 第六批并行产出，0 警告，`hits=0`，`leanchecker rc=0`（9.35s） |
| T009-c | `DirectedTrajectorySystem`（`fwdPath`/`fwdKey`、`fwdKey_reversal_crosses`、`sideSystem` 全局双向序） | DONE | 第六批并行产出，0 警告，`hits=0`，`leanchecker rc=0`（9.05s） |
| T009-d | `ActualPairResources`（`faceEntrySide`、`directedExitPair_paperPairCondition`、`actualPairResources`） | DONE | 第六批并行产出，0 警告，`hits=0`，`leanchecker rc=0`（9.16s） |
| T009-e | `UnconditionalTheorem11`（`actualTrace`、`topological_quasiplanar_108_k2_n`、`edgeCount_eq_card_edgeFinset`、`topological_quasiplanar_108_k2_n_edgeFinset`、`topological_quasiplanar_uniform_O_k2_n`） | DONE | 第六批并行产出并补强等价定理，0 警告，`hits=0`，公理审计仅标准公理，`leanchecker rc=0`（11s） |
| MAIN-01 | 无条件拓扑 Theorem 1.1（`O(k²n)`）接入根模块 `PSS` 并按 P0-2 完成 `leanchecker --verbose` 验收 | DONE | `PSS` 全量编译 `127/127`（`failed=0`），`UnconditionalTheorem11` 依赖闭包 `90` 模块；核心 9 模块 `leanchecker --verbose` 全部 `rc=0`（注：前缀全量 `leanchecker --verbose PSS` 于 581s 报 SIGSEGV `rc=139`，未计为 PASS，已如实记录） |

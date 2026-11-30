# Our-Proof (Shen–Li) 第2、3节 Lean 独立复现（2026-11-30，云容器）

- 仓库 Our-Proof/The-global-1-plus-2-Goldbach-conjecture @ d5de7d8279fa276736c7413eae9557bd59670378，目录 section-2-3-lean
- Lean 4.35.0 (eb6cafb7)，Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679（cache.mathlib.org 缓存，9031 文件）
- grh-lean lsernau/grh-lean @ 72fead102f663d5c7a407964a13dc0cf9d977207（仅无条件版需要）
- 依赖脚本：chen_theorem @11dcca8（sha256 校验通过）；zeta @4704234、PrimeNumberTheoremAnd @16a8986、LeanArchitect @9f3bb53、zeta-23 @cec57f9 —— codeload tar 包被代理拦截，改为 git 按同一固定提交拉取后用脚本自带 --source 参数导入（内容等价）
- 机器：4 核，15 GB 内存，Linux x86_64

## 结果
- `lake build ChenSections`：全部通过（375 个 ChenSections 模块 + 依赖），无错误；约 07:04 开始、07:31 完成（约 27 分钟，Mathlib 用缓存）
- `lake env lean AuditCore.lean`：「The core proofs use the explicit GRH input.」（核心证明未加载上游 RH / Dirichlet 临界线证明）
- `#print axioms`：
  - ChenSections.section_two_under_grh：[propext, Classical.choice, Quot.sound]
  - ChenSections.section_three_under_grh：[propext, Classical.choice, Quot.sound]
  - 无 sorryAx，无 Lean.ofReduceBool（即无 native_decide）；源码 grep 亦无 sorry/native_decide
- GRH 为显式 Prop 前提 `ChenSections.GeneralizedRiemannHypothesis`（Mathlib RiemannHypothesis + 本原 Dirichlet L 函数临界带零点 Re=1/2）

## 未复现
- `ChenSections.CheckedUpstream`（经 grh-lean 导出无条件版 section_two/section_three）：上游约 1601 个文件，2 小时构建上限内编到约 730 个，用户决定到此为止。故 Audit.lean（2064 条定理全量审计）与 leanchecker 未在本复现中运行。

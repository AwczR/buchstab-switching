# 孪生素数陈氏定理：完整形式化的分块方案与资源估算

写于 2026-11-30。目标是交给社区分块完成并投稿。每一块都能单独编译、单独验收，最后再拼装。

## 两个目标

| 目标 | 内容 | 是否需要格子 | 难度 |
| :--- | :--- | :--- | :--- |
| **目标 1：lean-eval 投稿** | 无条件证明 `chen_theorem`：存在无穷多个素数 p，使 p+2 为素数或两素数之积 | 不需要。只用 log x ≥ 4600 的 Lean 尾段，再接上 grh-lean | 工程活，代码都已存在 |
| **目标 2：全范围定理进 Lean** | 对一切 x ≥ 3，计数 > 0.0059·𝔖(2)·x/(log x)² | 需要。482 格要在 Lean 内核中验证 | 新的形式化工作 |

目标 1 可以先投；目标 2 是长期项目。

---

## 目标 1：lean-eval `chen_theorem` 投稿

- 题目：https://github.com/leanprover/lean-eval （问题 `chen_theorem`，陈述为 `{p : ℕ | p.Prime ∧ HasAtMostTwoPrimeFactors (p + 2)}.Infinite`）
- 排行榜：https://lean-lang.org/eval/ ；投稿入口：https://lean-lang.org/eval/submit/
- 版本：lean-eval 的 `stacks` 配置是 Lean `v4.35.0` + Mathlib `56a00585`，与 grh-lean、Our-Proof、`twin-ourproof/` 的锁定版本**完全一致**，不需要移植。投稿服务按 `lean-toolchain` 和 `lakefile.toml` 里的依赖锁定自动选配置。
- 允许的公理：`propext`、`Classical.choice`、`Quot.sound`。
- 只有 `Submission.lean` 和 `Submission/**` 会覆盖到干净的工作区上，所以所有依赖都要内联进 `Submission/`。

### 分块

| 块 | 内容 | 规模 | 单块验收标准 | 资源（单块） | 现状 |
| :--- | :--- | ---: | :--- | :--- | :--- |
| **G** | grh-lean 的 `grh-compact`（RH 与狄利克雷 GRH，Alpöge 论证），锁定提交 `72fead10` | 796 个文件，约 11.3 万行 | `lake build` 通过；`scripts/PrintAxioms.lean` 五个结果都只含三个标准公理 | 12 核约 1–2 小时，24 GB 内存（上游 README 数据） | 上游已用 Comparator 验收过；我们这边未编完 |
| **S** | Our-Proof 第 2–3 节 Lean（`ChenSections`） | 375 个文件，约 5.8 万行 | `lake build ChenSections`；`section_three_under_grh` 公理只含三个标准公理 | 4 核约 30 分钟（有 Mathlib 缓存时） | **已编译通过** |
| **T** | 孪生移植（`TwinSections`） | 20 个文件，约 2,300 行 | `lake build TwinSections`；`chen_theorem_under_grh` 公理只含三个标准公理 | 4 核几分钟 | **已编译通过**（`twin-ourproof/`） |
| **L** | 拼接：用 grh-lean 的结论替换 GRH 前提 | 约 20 行 | 无参数的 `chen_theorem` 只含三个标准公理 | 依赖 G、S、T 的产物，几分钟 | 模板现成：Our-Proof 的 `CheckedUpstream.lean` 正是这么做的（3 行） |
| **P** | 打包成 `Submission.lean` + `Submission/**`，本地跑 lean-eval 的 Comparator | 约 1,200 个文件、17.5 万行搬进 `Submission/` | Comparator 接受 | 64 GB 内存、几小时（参照 grh-lean 跑 Comparator 的数据） | 未开始 |

块 L 的写法（照 Our-Proof `CheckedUpstream.lean`）：

```lean
theorem manuscript_grh : ChenSections.GeneralizedRiemannHypothesis where
  riemann := riemannHypothesis
  primitive_zero_on_line := LFunction_eq_zero_re_of_isPrimitive

theorem chen_theorem : {p : ℕ | p.Prime ∧ HasAtMostTwoPrimeFactors (p + 2)}.Infinite :=
  TwinSections.chen_theorem_under_grh manuscript_grh
```

`chen_theorem_under_grh` 的陈述与 lean-eval 的 `chen_theorem` 逐字一致；GRH 前提与 grh-lean 结论的定义一致性已用 `isDefEq` 核对过。

### 目标 1 总资源

- **一台 16 核、64 GB 内存的机器，约半天**：G 编 1–2 小时，S+T 半小时，P 的 Comparator 几小时。
- 块 G、S+T 可以在不同机器上并行编，各自用自己的产物验收。
- P 需要所有代码放在同一个工作区，必须一台大内存机器跑完。
- 人力：打包时需要处理模块路径和命名空间冲突（把三个项目都放到 `Submission/` 下），估计 1–2 人日。

---

## 目标 2：全范围定理进 Lean

现状：log x ≥ 4600 已在 Lean 中证明；拼装定理 `TwinSections.twin_full_range_of_premises` 已在 Lean 中，它把小段和中段作为显式前提。

### 分块

| 块 | 内容 | 建议 |
| :--- | :--- | :--- |
| **A（小段）** | x ≤ 10^18 用孪生素数计数表 | 保留为显式前提，和 k2 的 `SmallEvenPremise`、Our-Proof 的做法一致：到 10^18 的计数没法在 Lean 内核里重算。可以在内核里直接证明一小段（比如 x ≤ 10^6）作为补充 |
| **B（通用验证器）** | 一条参数化的逐格可靠性定理：对任意 [a, b]，若一组有理数证书满足某些可判定不等式，则该区间内计数下界成立 | 新工作的主体，对应课题清单中的 H1、H2、D5、E3、E4、E6、M1、M2。详细拆分见 `/mnt/project-files/sieve-formalization/筛法形式化课题清单.md`（约 45 题、四期） |
| **C（482 格数据）** | 每格一个 Lean 模块，或每 8–16 格一个模块，只含证书数据和一次 `decide`／`norm_num` 调用 | 天然可分：每个模块独立编译、独立验收，适合分给社区 |
| **D（覆盖拼装）** | 482 格首尾相接覆盖 [47.4375, 4600] | 对应 H3，k2 的 `CoverAll` 有现成写法 |

### 目标 2 资源估算（粗略，未做原型）

- **新写的通用定理（块 B）**：3–5 万行，这是主要人力。按课题清单的四期，估计 **2–4 人月**，可以拆给多人并行，关键路径是 H1 → H2。
- **格子数据（块 C）**：k2 的 Goldbach 部分约 2,400 格、50 万行；孪生只有 482 格，估计 **10–15 万行**。
- **编译**：k2 全量（约 7,000 个文件、60 万行）在 4 核机器上要一天左右。孪生格子部分约为其 1/4–1/3，按块拆开后**每块几分钟到几十分钟，单块 8–16 GB 内存**；总计约 **50–100 核时**，分给社区后单人负担很小。
- **验收**：每块编译通过并 `#print axioms` 只含三个标准公理；最后由一台机器拉取所有块的产物做拼装和一次 Comparator。

### 风险

- 孪生格子用的是 Our-Proof 第 4 节验证器的移植，其中一些分析推导（见 `NOTES.md`）只在 Python 里，块 B 要把它们写成 Lean 定理。
- 现在的格子是按 Python 验证器的数值切的；Lean 版的数值包络可能稍松，个别格子可能需要切细重算。

---

## 建议顺序

1. 先做目标 1：一台 16 核、64 GB 机器，半天到一天完成 G → L → P，然后投稿 lean-eval。
2. 目标 2 按课题清单的第一期题目开放给社区，同时把 482 格的数据管线（块 C 的模板）先做出来，方便以后批量分发。

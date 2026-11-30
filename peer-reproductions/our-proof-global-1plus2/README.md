# 同行复现：Our Proof《The global 1+2 Goldbach conjecture》

**祝贺 Our Proof 团队（Zihao Shen、Nero Ziyu Li）完成 GRH 下全局 1+2 的工作。** 在陈氏定理 60 周年之际，我们作为同期独立开展同一问题的团队，对他们公开的验证材料做了同行复现。本目录记录我们实际运行了什么、得到了什么，以及这些结果能说明什么、不能说明什么。

- 对象仓库：[`Our-Proof/The-global-1-plus-2-Goldbach-conjecture`](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture)，commit `d5de7d8`
- 论文：Zenodo record [24603388](https://zenodo.org/records/24603388)
- 复现日期：2026-11-30
- 机器：Linux 云容器，4 核，15 GB 内存，Python 3.13
- 论文中的对应小节：`paper/k2/main.tex`，Section “Reproduction of the Contemporaneous Our Proof Certificate”（`sec:ourproof-repro`）

## 结果一览

| 部分 | 范围 | 做法 | 结果 |
|---|---|---|---|
| 第 4 节数值证书：读取校验 | 43 ≤ log N ≤ 4600 | 作者代码 `python -B verify.py`，未改动 | 104 个 run、2,019 个闭区间首尾相接覆盖 [43, 4600]；最小 margin 0.000011896，在 [949/16, 15185/256] |
| 第 4 节数值证书：全部重算 | 43 ≤ log N ≤ 4600 | 作者代码 `python -B verify.py --replay all` | **104/104 个 run 全部复现**，逐行与记录一致 |
| 独立重新实现 | 189 ≤ log N ≤ 4600 | 我们自己写的验证器（`indep-verifier/`），只依据论文的解析说明 | **910 个连续格子全部为正**，最小 net +0.00997，在 [200, 201]；最大 +0.0515；约 9.6 CPU 小时 |
| 第 2、3 节 Lean 形式化（GRH 条件版） | [42.83, 43] 与 log N ≥ 4600 | Lean v4.35.0 + Mathlib `56a0058`，`lake build ChenSections` | **全部通过**（375 个模块，约 27 分钟）；`section_two_under_grh`、`section_three_under_grh` 只依赖 propext、Classical.choice、Quot.sound，无 sorry，无 native_decide；`AuditCore` 确认 GRH 是显式前提 |
| 第 2、3 节 Lean 形式化（无条件版） | 同上 | `ChenSections.CheckedUpstream`，经 grh-lean `72fead1` | **未复现**：上游构建在时限内没有完成，`Audit.lean` 全量审计和 leanchecker 未运行 |

## 常数比较的标记约定

比较我们和作者的同一个量时，统一用下面的标记：

- **↑**：这个量是下界，数值越大越紧（越强）。例如 net、普通筛预算。
- **↓**：这个量是上界或上界里的常数，数值越小越紧。例如开关主项、特征余项、零点计数常数。
- **加粗**：两者中更紧的那个值。
- 两个值都是已证明的界，标记比较的是紧度，不是对错。更紧只说明估计没那么保守，不说明另一方有误。

在作者的格子 [310, 315] 上：

| 量 | 方向 | 我们 | 作者日志（run 095） |
|---|---|---|---|
| 普通筛预算 | ↑ | **0.232106** | 0.231056 |
| 开关主项 | ↓ | **0.220131** | 0.229792 |
| 特征余项 | ↓ | 0.002493 | **0.000968** |
| net | ↑ | **0.009482** | 0.000296 |
| 零点计数常数 | ↓ | **8.52** | 12 |

## 文件

- `replay-logs/`：作者代码的运行日志。
  - `op_verify.log`：读取校验。
  - `op_replay_all.log`：全部重算，run 001–103。容器在 run 104 进行中重启。
  - `op_replay_104.log`：run 104（[3600, 4600]）单独重算，用时 11 分 15 秒。
- `lean/`：Lean 重建的汇总（`SUMMARY.md`）、环境（`environment.txt`）、公理输出（`auditcore.log`、`auditgrh.log`）和无条件版的部分构建日志。依赖脚本中被代理拦截的 tar 包下载，改为用 git 按脚本里的同一固定提交拉取。
- `indep-verifier/`：独立验证器的源码、说明（`README.md`）和 910 个格子的逐格记录（`cover_189_4600.json`）。
  - 重跑方法：`python3 mkprimes.py`，然后 `python3 cover.py 200 201`。在干净目录下重跑 [200, 201]，得到 net = 0.009971959…，与记录一致。

## 独立性和局限

- **重算（replay）** 用的是作者的代码。它说明证书可以复现、日志没有误记，但查不出代码与论文公式之间的不一致。
- **独立重新实现** 只依据论文的 `section-4/analytic-bounds.tex`，没有打开作者的 verifier 和内部审查脚本。作者日志只在我们算完后用于对照。格子划分和筛法参数（z、y、θ、分段、网格）是我们自己选的。外部输入与论文相同：Dirichlet L 函数的 GRH、Grenié–Molteni 的等差数列估计（论文式 (1)）、Lee–Nosal 在 RH 下的显式界。其余部分都重新推导，例如零点计数常数（↓），我们得到 **8.52**，论文用的是 12。
- 独立实现**不覆盖** 43 ≤ log N ≤ 189，其中包括二次权的范围和作者最紧的格子。这一段只有作者代码的重算。
- 我们的验证器是向外舍入的浮点计算，不是 Lean 证书。
- Lean 部分只复现了 GRH 条件版；经 grh-lean 的无条件版没有复现。
- 我们自己的 1+2 形式化走的是另一条路线，**不是**对他们证明的验证。

---

# Peer reproduction: Our Proof, *The global 1+2 Goldbach conjecture*

**Congratulations to the Our Proof team (Zihao Shen and Nero Ziyu Li) on their work on the global 1+2 problem under GRH.** We worked on the same problem independently and at the same time, and we reproduced their public verification materials as peers. The table above lists what we ran.

- **Replay of their code:** all 104 runs of their Section 4 certificate were recomputed by `verify.py --replay all` and matched the recorded rows. The 2,019 cells cover [43, 4600] with smallest margin 0.000011896.
- **Independent re-implementation on 189 ≤ log N ≤ 4600:** 910 consecutive cells, all positive. The smallest net lower bound is +0.00997, on [200, 201].
- **Lean (Sections 2–3), GRH-conditional version:** `lake build ChenSections` (Lean v4.35.0, Mathlib `56a0058`) completed without errors. `section_two_under_grh` and `section_three_under_grh` depend only on propext, Classical.choice and Quot.sound, with no sorry and no native_decide; `AuditCore` confirms GRH is an explicit hypothesis.
- **Not reproduced:** the unconditional variant `CheckedUpstream` through grh-lean `72fead1` did not finish building within our time limit, so the full `Audit.lean` audit and leanchecker were not run.

The replay uses the authors' code, so it cannot detect a mismatch between code and manuscript. The re-implementation shares the manuscript's external inputs (GRH, the Grenié–Molteni progression bound, the Lee–Nosal explicit bounds) and does not cover 43 ≤ log N < 189. Our own formalization follows a different route and is not a verification of theirs.

**Marking convention for compared constants.** ↑ marks a lower bound (larger is tighter), ↓ an upper bound or a constant in one (smaller is tighter), and the tighter value is in bold. Both values are proven bounds, so the mark compares sharpness, not correctness. See the table in the Chinese section above.

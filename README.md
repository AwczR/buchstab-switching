> **致陈氏定理提出60周年：为百万人的数学**
> *Dedicated to the 60th Anniversary of Chen's Theorem (1966–2026): Mathematics for the Millions.*

[中文说明](#buchstab-switching) · [English Overview](#english-overview) · [English README](README.en.md) · [论文 A（1+2）](paper/k2/main.pdf) · [论文 B（孪生素数）](paper/twin/main.pdf) · [同期独立工作](#同期独立工作致敬) · [本地复现与提交报告](k2/reproduction-reports/README.md) · [校验和锁](k2/verification/v2/CHECKSUMS.md5)

---

# buchstab-switching

本项目给出陈氏定理两种形式的**全范围显式版本**。陈景润（1966 年宣布，1973 年发表）证明了：*每一个充分大的偶数都可以表示为一个素数及一个不超过两个素数的乘积之和*，并对 $p+h$ 给出了同类结论，但只对"充分大"成立。本项目把两种形式都推到了全范围：

**定理 A（哥德巴赫部分，1+2）**　每个偶数 $N \ge 4$ 都可以写成

```math
N = p + m \qquad \bigl(p \text{ 为素数},\; m \text{ 为素数或两个素数之积}\bigr).
```

**定理 B（孪生素数部分）**　对一切实数 $x \ge 3$，

```math
\bigl|\lbrace \,2<p\le x:\ p \text{ 为素数},\ p+2 \text{ 无平方因子},\ \Omega(p+2)\le 2\,\rbrace\bigr| \;>\; 0.0059\,\mathfrak S(2)\,\frac{x}{(\log x)^2} \;\approx\; 0.004374\,\frac{x}{(\log x)^2}.
```

**推论**　存在无穷多个素数 $p$，使 $p+2$ 为素数或两个素数之积。

| | 定理 A（哥德巴赫部分） | 定理 B（孪生素数部分） |
| :--- | :--- | :--- |
| 目录 | [`k2/`](k2/README.md) | [`twin-ourproof/`](twin-ourproof/TWIN_README.md)、[`twin-cells/`](twin-cells/README.md)（与 Our Proof 联合） |
| 顶层定理 | `BuchstabSwitchingK2.all_even_one_plus_two_pure_grh` | `TwinSections.twin_full_range_of_premises`、`TwinSections.chen_theorem_under_grh` |
| 构成 | $N \lt  4\times10^{18}$ 经典验证 + $N \ge 4\times10^{18}$ 全 Lean | $x \le 10^{18}$ 孪生素数表 + 482 格 + $\log x \ge 4600$ Lean |
| 论文 | [paper/k2](paper/k2/main.pdf) | [paper/twin](paper/twin/main.pdf) |

GRH 由 [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) 给出（两边的 GRH 陈述均与其逐字对齐）。定理 A 中 $m\gt 1$ 的 Lean 陈述以 [PR #23](https://github.com/Visio-Vanitas/buchstab-switching/pull/23) 合并后为准；原始表述与对照见[第 4 节](#4-陈氏定理两部分陈景润原始表述与本项目的显式版本)。

[K2 中文说明](k2/README.md) · [顶层定理源码](k2/BuchstabSwitchingK2/AllEvenOnePlusTwo.lean) · [论文 PDF](paper/k2/main.pdf) · [v2 开发机验收记录](k2/reproduction-reports/v2-2026-11-29.md) · [复现指南与 PR 模板](k2/reproduction-reports/README.md)

### 核心可信性保证（零额外假设、零第三方 Lean 依赖）

- **纯 Dirichlet GRH，无任何未证明附加猜想**：除 `DirichletLNonvanishingRightOfHalf` 之外，在 $[4 \times 10^{18}, \infty)$ 上不依赖任何超越平方根 / 次平方根分布假设或外部文献公理前提；v2 已在 Lean 内核中完成全部 18 个精细分块的 264 个舍入（rounded）证书分片并接入顶层定理（`SwF1RoundedAll`）。
- **零 `sorry`**：全部证明模块均不含 `sorry`（`sorry` 仅出现在独立挑战签名文件 [`k2/Challenge.lean`](k2/Challenge.lean) 的声明占位符中，供与主定理做定义同一性核验）。
- **零自定义 `axiom`**：全部已证明定理的 `#print axioms` 严格仅包含 Lean 4 核心公理 `[propext, Classical.choice, Quot.sound]`（部分可判定内核证书仅含 `[propext]`）。
- **零 `native_decide`**：全部有限区间筛法证书、素数网格检验与数值界均在 Lean 4 内核中直接归约验证，不信任编译器外部求值。
- **零第三方 Lean 仓库依赖**：`k2/` 仅依赖官方 **Lean `v4.36.0`**（`k2/lean-toolchain`）与官方 **Mathlib**（锁定提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）。（本分支中的配套包 `k3/`、`k4/` 使用 Lean `v4.37.0-rc1` 与 Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`。）
- **与上游 GRH 陈述逐字定义对齐**：`DirichletLNonvanishingRightOfHalf` 逐字采自 [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)（提交 `72fead102f663d5c7a407964a13dc0cf9d977207`，`grh-compact/src/Statements.lean`），并由 [`k2/AxiomsCheckK2.lean`](k2/AxiomsCheckK2.lean) 以 `Iff.rfl` 核验与 [`k2/Challenge.lean`](k2/Challenge.lean) 全部五个核心谓词的定义等价性。

### v2 验证统计与完整性校验锁（MD5 / SHA-256）

| 指标 | 记录 |
| :--- | :--- |
| 证明锁定提交（Commit SHA） | [`c47c50856b`](https://github.com/Visio-Vanitas/buchstab-switching/commit/c47c50856b)（详见 [v2 验收记录](k2/reproduction-reports/v2-2026-11-29.md)） |
| `k2/` 源码规模与对象统计 | `6,960` 个 `.lean` 文件、`599,884` 行、`6,953` 个已编译 `.olean`；切换审计目录 `1,427` 对零缺失/过期（[`stats.json`](k2/verification/v2/stats.json)） |
| 有限精细证书覆盖 | 18 个精细分块的全部 `264` 个 rounded 证书分片已通过 `SwF1RoundedAll` 接入顶层定理 |
| `k2/AxiomsCheckK2.lean` | **PASS**（`3.51s`，4 个顶层定理及全部 `247` 组公理清单仅含 `[propext, Classical.choice, Quot.sound]`；[`AxiomsCheckK2.log`](k2/verification/v2/AxiomsCheckK2.log)） |
| `python3 scripts/quick_verify.py` | **4/4 PASS**（[`quick_verify.log`](k2/verification/v2/quick_verify.log)） |
| 模块回放与完整导出 | `leanchecker -v BuchstabSwitchingK2.AllEvenOnePlusTwo` **PASS**（`5.55s`，[`leanchecker.log`](k2/verification/v2/leanchecker.log)）；`leanexport` 导出 `all_even_one_plus_two_pure_grh` 耗时 `300.23s`（`5,665,725,784 B`，`151,053` 条定理记录，[`export.json`](k2/verification/v2/export.json)） |

关键锁定文件的 MD5 与 SHA-256 校验锁（清单文件：[`CHECKSUMS.md5`](k2/verification/v2/CHECKSUMS.md5) · [`CHECKSUMS.sha256`](k2/verification/v2/CHECKSUMS.sha256)）：

| 锁定文件 | 字节数 | MD5 | SHA-256 |
| :--- | ---: | :--- | :--- |
| [`k2/Challenge.lean`](k2/Challenge.lean) | `3,291` | `7419a9fa66a36925cbf11e4042939c45` | `0b8c7f87471eac7790454fd7228c484bb51fdf72852e5fca36e0358b83f8d61e` |
| [`k2/AxiomsCheckK2.lean`](k2/AxiomsCheckK2.lean) | `33,397` | `4418bd2a949b0699ba7f7d8d499232b4` | `1ab967a270dd4fe91d34d6e699d83cd1d2e85e8105c0daf0a7bd4b625473bdd8` |
| [`k2/BuchstabSwitchingK2/AllEvenOnePlusTwo.lean`](k2/BuchstabSwitchingK2/AllEvenOnePlusTwo.lean) | `2,333` | `21c7d9b690377e8bf9d4cb8bfa14e195` | `8540872d74e4b745a23749bb35989b2e0ec83ff7c802eaf959c059a07bc447ce` |
| [`k2/lean-toolchain`](k2/lean-toolchain) | `25` | `1d495bde372256f85d2b9ee8399626a0` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| [`k2/lake-manifest.json`](k2/lake-manifest.json) | `3,236` | `1691dc8d1fbf294e5b42f1625797fb50` | `39f0cbd0a51dec94a3fc1c2011ab7aaf91fb51191daf1e78a086c5e78fc7f4be` |
| [`k2/lakefile.toml`](k2/lakefile.toml) | `555` | `472449dbc86587a6b1f2369393afabe5` | `7fbb8f535fb2480dcfee2d3dccc3c7be22e0a8c134d491d56b3276d63c39f20a` |
| [`paper/k2/main.pdf`](paper/k2/main.pdf) | `671,889` | `356c50258c4af323a81ec18ee6e23c73` | `7bcb0bcdcdd66198d43fc1a732ed75b78d081e8fcd07a7cf2d81ca5d7d390c33` |
| `theorems.ndjson`（`leanexport` 完整导出，不入库） | `5,665,725,784` | `d51f7116fb5fd57d542112ae83042d3c` | `f7395d97ce50e35cc258bde2fd26be27fd5e9f1b28c65f2a3464d70417fb54af` |

---

## 证明架构与仓库总览

### 1. `k2/` 纯 GRH 全局 1+2 四区间无缝拼接

整个偶数集合 $N \ge 4$ 在 [`k2/BuchstabSwitchingK2/AllEvenOnePlusTwo.lean`](k2/BuchstabSwitchingK2/AllEvenOnePlusTwo.lean) 中被闭区间无缝切分为四段（端点严格重叠闭合，无任何空隙）：

| 区间 | $\ln N$ 范围 | 证明模块与核心方法 | 前提 |
| :--- | :--- | :--- | :--- |
| $[4,  4 \times 10^{18})$ | $\lt  42.83$ | `External.SmallEvenPremise`（其中 $N \lt  200$ 已由 Lean 内核直接证毕） | 经典有限验证 |
| $[4 \times 10^{18},  10^{1600}]$ | $[42.83,  3685]$ | `FiniteSlabs/` 精细有限区间切换桥（18 个精细分块、原生纯 GRH RvM/Schoenfeld 界 + 位掩码素数筛 + 常规与切换内核证书，含 264 个 rounded 分片） | 仅纯 GRH |
| $[10^{1600},  10^{25000}]$ | $[3684,  57600]$ | `FiniteSlabs/CoarseLinearBridge.lean` 粗粒度线性筛桥（`551` 个单元，与精细段共同覆盖 `2,436` 个有限单元； $\mathrm{e}^{3684} \lt  10^{1600} \lt  \mathrm{e}^{3685}$ 且 $10^{25000} \lt  \mathrm{e}^{57600}$） | 仅纯 GRH |
| $[10^{25000},  \infty)$ | $\ge 57564.6$ | `TailPureGRH/EastTrackClosure.lean`（`chen_above_1e25000_pure_grh`，Bochner–Weil 与 Cesàro 显式公式 + 两阶段双线性筛 + 平滑 $B$-集色散，零外部文献公理） | 仅纯 GRH |

### 2. 同仓配套包

| 目录 | 目标（ $\forall$ 偶数 $N \ge 4$ ） | 概述 |
| :--- | :--- | :--- |
| [`k2/`](k2/README.md) | $1+2$（ $\Omega(m) \le 2$ ） | 主成果：纯 GRH 下所有偶数 $N \ge 4 \times 10^{18}$ 的完整端到端 Lean 4 形式化证明（`AllEvenOnePlusTwo`、`FiniteSlabs`、`TailPureGRH`、`SmoothExplicitFormula`、`PureGRHShowcaseK2`）。 |
| [`k3/`](k3/README.md) | $1+3$（ $\Omega(m) \le 3$ ） | 一步 Buchstab–Richert 加权切换筛：127 个有限区间（ $[4 \cdot 10^{18}, 10^{600})$ ）+ 渐近射线（ $[10^{600}, \infty)$ ，闭区间 `(H*)` 与 Selberg 平方筛）及 Lean 4 内核反射证明。 |
| [`k4/`](k4/README.md) | $1+4$（ $\Omega(\eta) \le 4$ ） | Brun 分块筛（ $[4 \cdot 10^{18}, 10^{500})$ ，58 段）+ 闭区间 `(H*)` 线性筛（$[10^{500}, \infty)$ ，参数 $\varepsilon = 1/80$）及 Lean 4 规约证明。 |
| [`shared/`](shared/README.md) | 共享基础 | 线性筛与分块筛基础笔记、`(H*)`/`C₁, C₂` 认证脚本及校验输入。 |

### 3. 孪生素数陈氏定理（`twin-ourproof/`、`twin-cells/`，与 Our Proof 联合）

**定理**　对一切实数 $x \ge 3$，

```math
\bigl|\lbrace \,2<p\le x:\ p \text{ 为素数},\ p+2 \text{ 无平方因子},\ \Omega(p+2)\le 2\,\rbrace\bigr| \;>\; 0.0059\,\mathfrak S(2)\,\frac{x}{(\log x)^2} \;\approx\; 0.004374\,\frac{x}{(\log x)^2},
```

其中 $\mathfrak S(2)=2e^{-\gamma}\prod_{p\gt 2}\bigl(1-(p-1)^{-2}\bigr)=0.74130\ldots$。

**推论**　存在无穷多个素数 $p$，使 $p+2$ 为素数或两个素数之积（lean-eval 的 `chen_theorem`）。

GRH 由 [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) 给出（陈述经 `isDefEq` 核验一致）。

| 区间（ $L=\log x$ ） | 方法 | 片数 |
| :--- | :--- | ---: |
| $3 \le x \le 10^{18}$ | 已发表孪生素数计数 $\pi_2(10^k)$ | 1 张表 |
| $[47.4375, ~4600]$ | Our Proof 第 4 节格子验证器的孪生移植 | 482 格 |
| $L \ge 4600$ | Lean 4：`TwinSections.twin_section_three_under_grh` | 1 |

[Lean 说明](twin-ourproof/TWIN_README.md) · [格子证书与复现](twin-cells/README.md) · [论文 PDF](paper/twin/main.pdf)

### 4. 陈氏定理两部分：陈景润原始表述与本项目的显式版本

**陈景润的原始定理**（1966 年宣布于《科学通报》17 (1966) 385–386；完整证明见 Chen Jing-run, *On the representation of a larger even integer as the sum of a prime and the product of at most two primes*, Sci. Sinica 16 (1973) 157–176）：

> 每一个充分大的偶数都可以表示为一个素数及一个不超过两个素数的乘积之和。

论文中的两个定理（记号按原文整理）：

- **定理 I**　记 $P_x(1,2)$ 为满足 $x-p=p_1$ 或 $x-p=p_2p_3$ 的素数 $p\le x$ 的个数（$p_1,p_2,p_3$ 为素数）。则对充分大的偶数 $x$，
  ```math
  P_x(1,2) \ge \frac{0.67\,x\,C_x}{(\log x)^2},\qquad C_x=\prod_{p>2}\Bigl(1-\frac{1}{(p-1)^2}\Bigr)\prod_{p>2,\ p\mid x}\frac{p-1}{p-2}.
  ```
- **定理 II**　对固定偶数 $h$，记 $P_x(1,2)$ 为满足 $p+h=p_1$ 或 $p+h=p_2p_3$ 的素数 $p\le x$ 的个数。则对充分大的 $x$，
  ```math
  P_x(1,2) \ge \frac{0.67\,x\,C_h}{(\log x)^2}.
  ```
  取 $h=2$ 即孪生素数部分，此时 $0.67 C_2^{\text{原文}} = 0.335 C_2$（$C_2 = 2\prod_{p\gt 2}(1-(p-1)^{-2}) \approx 1.3203$）。

原始定理只对"充分大"的 $N$、$x$ 成立，没有给出具体门槛。

**本项目与 Our Proof 的显式版本**（GRH 由 [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) 给出）：

- **定理 A（哥德巴赫部分）**　每个偶数 $N \ge 4$ 都可以写成 $N=p+m$，其中 $p$ 为素数，$m$ 为素数或两个素数之积。（来源：Our Proof 与 `k2/`；以 [PR #23](https://github.com/Visio-Vanitas/buchstab-switching/pull/23) 合并后 $1\lt m$ 的 Lean 陈述为准。）
- **定理 B（孪生素数部分）**　对一切实数 $x \ge 3$，
  ```math
  \bigl|\lbrace \,2<p\le x:\ p \text{ 为素数},\ p+2 \text{ 无平方因子},\ \Omega(p+2)\le 2\,\rbrace\bigr| > 0.0059\,\mathfrak S(2)\,\frac{x}{(\log x)^2} \approx 0.004374\,\frac{x}{(\log x)^2}.
  ```
  （来源：第 3 节。）
- **推论**　存在无穷多个素数 $p$，使 $p+2$ 为素数或两个素数之积。

| | 陈景润（1973） | 本项目 |
| :--- | :--- | :--- |
| 适用范围 | 充分大（未给出门槛） | 哥德巴赫：一切偶数 $N\ge4$；孪生：一切 $x\ge3$ |
| 孪生部分的常数 ↑（下界，越大越强） | **$0.335 C_2$** | $0.0059 \mathfrak S(2)\approx 0.0033 C_2$ |
| 验证方式 | 纸笔证明 | Lean 4 形式化 + 数值证书 |

---

## 同期独立工作致敬

我们在此诚挚地致敬由 **Zihao Shen** 与 **Nero Ziyu Li** 牵头的 **Our Proof** 团队——其项目 **[The-global-1-plus-2-Goldbach-conjecture](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture)**（项目主页：[our-proof.com/goldbach](https://our-proof.com/goldbach)）是与本项目同期独立开展的纯 GRH 全局 $1+2$ 研究工作。此外，本项目成员已对其所声称的证明链条，外部引理和数值证书进行**了严格的独立重放和验证**，结论为**正确**，在此，笔者由衷地向他们表示祝贺！

尤为难得的是，**Our Proof 同为华人研究团队**。在陈氏定理提出 60 周年（1966–2026）这一值得铭记的年份里，两支独立的华人研究团队不约而同地从各自独立的技术路线出发，将广义黎曼猜想下的陈氏 $1+2$ 定理推进至全体偶数。科学的进步离不开彼此独立的探索与交叉印证，我们诚挚鼓励所有读者同时研读、比较并交叉检验两项独立工作的数学思路与验证细节。我们也将积极探讨合作的可能性，携手解决更多有趣的数学难题！

---

## 致敬华罗庚先生与陈景润先生 · 邀请社区独立复现

华罗庚先生毕生倡导「**为百万人的数学**」，始终相信数学的尊严在于走向大众、接受所有人的检验；1966 年，陈景润先生宣布陈氏定理（ $1+2$ ），以惊人的坚韧与精妙的筛法构造为这一经典数论难题树起丰碑。六十年后的今天，交互式定理证明器赋予了「为百万人的数学」新的时代内涵：无论身处世界何地，任何一位研究者、工程师、在校学生或数学爱好者，都不必盲信任何人的权威，只需在自己的电脑上运行 Lean 4 内核，就能亲手、逐行检验这个跨越从 $4 \times 10^{18}$ 到无穷远的完整证明。

我们诚挚邀请您在本地独立复现本项目的验证流程，并将您的复现记录通过 Pull Request 提交到 [`k2/reproduction-reports/`](k2/reproduction-reports/README.md) 目录中。

### 本地复现步骤（`k2/` 主证明）

请先安装 [`elan`](https://github.com/leanprover/elan)（将自动匹配 `k2/lean-toolchain` 中的官方 `leanprover/lean4:v4.36.0`），然后运行：

```bash
git rev-parse HEAD
cd k2

# 0. 核验核心规格与锁定文件的 MD5 / SHA-256 校验锁
md5sum -c verification/v2/CHECKSUMS.md5       # macOS 可用 md5 与校验表逐项比对
sha256sum -c verification/v2/CHECKSUMS.sha256 # macOS 可用 shasum -a 256 -c

# 1. 获取官方 Mathlib 预编译缓存
lake exe cache get

# 2. 编译完整形式化证明与挑战声明
lake build Challenge BuchstabSwitchingK2

# 3. 审计全部公理依赖与 Challenge.lean 的定义同一性（Iff.rfl）
lake env lean AxiomsCheckK2.lean

# 4. 运行自动化完整性检查（零浮点、证书一致、零 sorry/admit/axiom/native_decide）
python3 scripts/quick_verify.py

# 5. 使用官方 v4.36.0 内置独立内核回放主装配件模块
lake env leanchecker -v BuchstabSwitchingK2.AllEvenOnePlusTwo
```

如需运行 `leanexport`、`leanchecker-paranoid`、`lean4lean`、`nanoda_bin` 或 `bash comparator/run_comparator.sh` 进行完整导出的外部类型检查，请参见 **[`k2/reproduction-reports/README.md`](k2/reproduction-reports/README.md)** 中的完整流程、通过标准与资源提示。

验证完成后，欢迎参考 **[`k2/reproduction-reports/README.md`](k2/reproduction-reports/README.md)**，复制 **[`k2/reproduction-reports/TEMPLATE.md`](k2/reproduction-reports/TEMPLATE.md)** 创建 `k2/reproduction-reports/<github-handle>-<YYYY-MM-DD>.md` 并发起 [Pull Request](https://github.com/Visio-Vanitas/buchstab-switching/pulls)，让您的独立验证成为公开记录的一部分！

<details>
<summary>展开查看配套包 <code>k3/</code>（1+3）与 <code>k4/</code>（1+4）的复现命令</summary>

```bash
# k3/ (1 + 3)
cd k3
lake exe cache get
lake build
lake env lean BuchstabSwitching/Sieve/AxiomsAudit.lean
lake env lean AxiomsCheckK3.lean
python3 scripts/quick_verify.py
python3 scripts/certify_omega_le_3.py
python3 scripts/generate_lean_data.py
bash comparator/run_comparator.sh

# k4/ (1 + 4)
cd k4/certificate
python3 -m unittest discover -s all_even_1p4/tests -t .
python3 -I all_even_1p4_ext/replay.py ../data/certificate/ladder_4e18_500_all.json ../data/certificate/tail/tail_at_500.json

cd ../lean/AllEvenOnePlusFour
lake exe cache get
lake build Challenge AllEvenOnePlusFour
lake env lean AxiomsCheck.lean
bash comparator/run_comparator.sh
```

</details>

---

## 致谢

衷心感谢以下社区、机构与团队对本工作的支持：

- 感谢**知乎**以及广大线上数学与形式化验证社区的朋友们在项目推进过程中给予的深入讨论、宝贵反馈与持续鼓励；
- 感谢 **阿里云（Alibaba Cloud）** 提供开发与评测算力基础设施；
- 感谢 **MiniMax** 以及为本项目自动化推理与形式化工程工具提供支持的各 **AI 模型团队**；
- 感谢 **Million Youth's Goldbach Organization** 的全体贡献者。

---

## English Overview

This repository gives **full-range explicit versions of both forms of Chen's theorem**. Chen (announced 1966, published 1973) proved that *every sufficiently large even number is the sum of a prime and a product of at most two primes*, and the analogous statement for $p+h$, both only for sufficiently large arguments.

**Theorem A (Goldbach half, 1+2).** Every even $N \ge 4$ can be written as $N = p + m$ with $p$ prime and $m$ a prime or a product of two primes.

**Theorem B (twin-prime half).** For every real $x \ge 3$,

```math
\bigl|\lbrace \,2<p\le x:\ p \text{ prime},\ p+2 \text{ squarefree},\ \Omega(p+2)\le 2\,\rbrace\bigr| \;>\; 0.0059\,\mathfrak S(2)\,\frac{x}{(\log x)^2} \;\approx\; 0.004374\,\frac{x}{(\log x)^2}.
```

**Corollary.** There are infinitely many primes $p$ with $p+2$ a prime or a product of two primes.

| | Theorem A (Goldbach half) | Theorem B (twin-prime half) |
| :--- | :--- | :--- |
| Directory | [`k2/`](k2/README.md) | [`twin-ourproof/`](twin-ourproof/TWIN_README.md), [`twin-cells/`](twin-cells/README.md) (joint with Our Proof) |
| Top-level theorem | `BuchstabSwitchingK2.all_even_one_plus_two_pure_grh` | `TwinSections.twin_full_range_of_premises`, `TwinSections.chen_theorem_under_grh` |
| Pieces | classical check for $N \lt  4\times10^{18}$ + full Lean for $N \ge 4\times10^{18}$ | twin-prime table for $x \le 10^{18}$ + 482 cells + Lean for $\log x \ge 4600$ |
| Paper | [paper/k2](paper/k2/main.pdf) | [paper/twin](paper/twin/main.pdf) |

GRH is supplied by [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean); both GRH statements are aligned with it verbatim. The Lean statement of Theorem A with $m\gt 1$ is as of [PR #23](https://github.com/Visio-Vanitas/buchstab-switching/pull/23).

See also the [manuscript PDF](paper/k2/main.pdf), [v2 verification record](k2/reproduction-reports/v2-2026-11-29.md), [reproduction guide & PR template](k2/reproduction-reports/README.md), [MD5/SHA-256 lockfiles](k2/verification/v2/CHECKSUMS.md5), and the standalone [English README](README.en.md).

### Trust & Dependency Footprint

- **Pure Dirichlet GRH only**: Zero beyond-$\sqrt{N}$ or sub-$\sqrt{N}$ distribution conjectures and zero external analytic literature axioms on $[4 \times 10^{18}, \infty)$. Version 2 compiles all 264 rounded certificate shards across the 18 fine chunks (`SwF1RoundedAll`) and wires them directly into the top-level theorems.
- **Zero `sorry`**, **zero custom `axiom`**, **zero `native_decide`**: Every proved theorem's `#print axioms` contains strictly `[propext, Classical.choice, Quot.sound]` (or `[propext]` on decidable kernel certificates); `sorryAx` appears exclusively on the standalone statement signature in [`k2/Challenge.lean`](k2/Challenge.lean).
- **Zero third-party Lean repositories**: `k2/` depends solely on official **Lean `v4.36.0`** and official **Mathlib** (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). (`k3/` and `k4/` on `main` use Lean `v4.37.0-rc1` with Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.)
- **Pinned upstream GRH statement**: `DirichletLNonvanishingRightOfHalf` is copied verbatim from [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) (commit `72fead102f663d5c7a407964a13dc0cf9d977207`, `grh-compact/src/Statements.lean`), with definitional agreement (`Iff.rfl`) across all five challenge predicates verified in [`k2/AxiomsCheckK2.lean`](k2/AxiomsCheckK2.lean).
- **Verified v2 Snapshot & Checksum Locks**: Proof commit [`c47c50856b`](https://github.com/Visio-Vanitas/buchstab-switching/commit/c47c50856b) · `6,960` Lean files (`599,884` lines) · `AxiomsCheckK2.lean` PASS (`3.51s`, `247` axiom lists checked) · `quick_verify.py` `4/4 PASS` · `leanchecker -v BuchstabSwitchingK2.AllEvenOnePlusTwo` PASS (`5.55s`) · `leanexport` completed (`300.23s`, `151,053` theorem records, MD5 `d51f7116fb5fd57d542112ae83042d3c`, SHA-256 `f7395d97ce50e35cc258bde2fd26be27fd5e9f1b28c65f2a3464d70417fb54af`) · `k2/Challenge.lean` MD5 `7419a9fa66a36925cbf11e4042939c45` / SHA-256 `0b8c7f87471eac7790454fd7228c484bb51fdf72852e5fca36e0358b83f8d61e` (full locks in [`CHECKSUMS.md5`](k2/verification/v2/CHECKSUMS.md5) and [`CHECKSUMS.sha256`](k2/verification/v2/CHECKSUMS.sha256)).

### Proof Decomposition (`k2/`) & Companion Packages

- **`[4, 4 × 10^18)`**: Classical finite verification interface `External.SmallEvenPremise` (`N < 200` proved inside the Lean kernel).
- **`[4 × 10^18, 10^1600]`** ($\ln N \in [42.83, 3685]$): Fine finite-slab switching across 18 chunks (including all 264 rounded certificate shards), backed by native pure-GRH RvM/Schoenfeld bounds, bitmask prime-grid sieving, and ordinary + switched kernel-checked certificates (`FiniteSlabs/`).
- **`[10^1600, 10^25000]`** ($\ln N \in [3684, 57600]$): Coarse linear-sieve bridge across `551` cells (`2,436` finite cells total) (`FiniteSlabs/CoarseLinearBridge.lean`).
- **`[10^25000, ∞)`**: Pure-GRH asymptotic tail via Bochner–Weil & Cesàro explicit formulas, two-stage bilinear sieving, and smoothed $B$-set dispersion (`TailPureGRH/EastTrackClosure.lean`, `chen_above_1e25000_pure_grh`).
- **Companion packages**: [`k3/`](k3/README.md) ($1+3$, $\Omega(m) \le 3$), [`k4/`](k4/README.md) ($1+4$, $\Omega(\eta) \le 4$), and [`shared/`](shared/README.md) (shared sieve notes & certifiers).

### Twin-prime Chen theorem (`twin-ourproof/`, `twin-cells/`, joint with Our Proof)

**Theorem.** For every real $x \ge 3$,
$\bigl|\lbrace 2\lt p\le x: ~p \text{ prime}, ~p+2 \text{ squarefree}, ~\Omega(p+2)\le 2\rbrace\bigr| \gt  0.0059 \mathfrak S(2) x/(\log x)^2 \approx 0.004374 x/(\log x)^2$,
where $\mathfrak S(2)=2e^{-\gamma}\prod_{p\gt 2}(1-(p-1)^{-2})=0.74130\ldots$
**Corollary.** There are infinitely many primes $p$ with $p+2$ prime or a product of two primes (lean-eval `chen_theorem`).

GRH is supplied by [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) (statement matched by `isDefEq`). Pieces: a table of $\pi_2(10^k)$ for $x \le 10^{18}$; 482 cells on $47.4375 \le \log x \le 4600$ (twin port of the Our Proof Section 4 verifier); Lean 4 for $\log x \ge 4600$ (`TwinSections.twin_section_three_under_grh`).
[Lean notes](twin-ourproof/TWIN_README.md) · [Cell certificates](twin-cells/README.md) · [Paper PDF](paper/twin/main.pdf)

### Chen's theorem, both halves: original statement and our explicit versions

**Chen's original theorem** (announced in Kexue Tongbao 17 (1966) 385–386; full proof in Chen Jing-run, *On the representation of a larger even integer as the sum of a prime and the product of at most two primes*, Sci. Sinica 16 (1973) 157–176): *every sufficiently large even number is the sum of a prime and a product of at most two primes.* Theorem I there gives $P_x(1,2) \ge 0.67 x C_x/(\log x)^2$ for large even $x$, with $C_x=\prod_{p\gt 2}(1-(p-1)^{-2})\prod_{p\gt 2, p\mid x}\frac{p-1}{p-2}$; Theorem II gives the same bound with $C_h$ for primes $p\le x$ with $p+h$ a prime or a product of two primes (for $h=2$: $0.335 C_2$, $C_2\approx1.3203$). Both hold only for sufficiently large arguments.

**Explicit versions (this project and Our Proof; GRH from grh-lean):**
- **Theorem A (Goldbach half).** Every even $N\ge4$ is $p+m$ with $p$ prime and $m$ a prime or a product of two primes (Our Proof and `k2/`; Lean statement with $1\lt m$ as of [PR #23](https://github.com/Visio-Vanitas/buchstab-switching/pull/23)).
- **Theorem B (twin half).** For every real $x\ge3$, $\bigl|\lbrace 2\lt p\le x: ~p\text{ prime}, ~p+2\text{ squarefree}, ~\Omega(p+2)\le2\rbrace\bigr| \gt  0.0059 \mathfrak S(2) x/(\log x)^2\approx0.004374 x/(\log x)^2$.
- **Corollary.** Infinitely many primes $p$ have $p+2$ prime or a product of two primes.

### Contemporaneous Independent Work

We warmly and objectively acknowledge **Our Proof** ([GitHub: `Our-Proof/The-global-1-plus-2-Goldbach-conjecture`](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture) | [Website: `our-proof.com/goldbach`](https://our-proof.com/goldbach)), led by **Zihao Shen** and **Nero Ziyu Li**, as contemporaneous independent work on the global $1+2$ problem under GRH. Notably, **Our Proof is also a Chinese research team**: on the 60th anniversary of Chen's theorem (1966–2026), it is inspiring to see two independent Chinese research teams contemporaneously push Chen's $1+2$ theorem under GRH all the way to every even integer via independent approaches. We strongly encourage readers to explore and cross-check both independent works.

### Tribute to Professors Hua Loo-Keng & Chen Jingrun — Reproduce & Open a PR

Professor **Hua Loo-Keng** championed *"Mathematics for the Millions"*, believing that mathematics belongs to everyone who engages with it; in 1966, Professor **Chen Jingrun** announced his landmark $1+2$ theorem. Sixty years later, formal verification in Lean 4 brings that spirit to life: any researcher, engineer, student, or enthusiast can independently check every logical step of this proof on their own machine without taking any author's word on faith.

```bash
git rev-parse HEAD
cd k2
md5sum -c verification/v2/CHECKSUMS.md5
sha256sum -c verification/v2/CHECKSUMS.sha256
lake exe cache get
lake build Challenge BuchstabSwitchingK2
lake env lean AxiomsCheckK2.lean
python3 scripts/quick_verify.py
lake env leanchecker -v BuchstabSwitchingK2.AllEvenOnePlusTwo
```

Once verified, please open a [Pull Request](https://github.com/Visio-Vanitas/buchstab-switching/pulls) adding your independent reproduction report to [`k2/reproduction-reports/`](k2/reproduction-reports/README.md) (`k2/reproduction-reports/<github-handle>-<YYYY-MM-DD>.md`, based on [`k2/reproduction-reports/TEMPLATE.md`](k2/reproduction-reports/TEMPLATE.md)).

### Acknowledgments

We gratefully acknowledge the support that made this work possible:

- Friends and participants from **Zhihu** and the broader online mathematics and formalization community for discussions, feedback, and encouragement;
- **Alibaba Cloud** for providing development and evaluation compute infrastructure;
- **MiniMax** and the **AI model teams** behind the automated reasoning and formalization tools used throughout this work;
- All contributors of **Million Youth's Goldbach Organization**.

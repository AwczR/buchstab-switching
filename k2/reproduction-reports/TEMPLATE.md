# 独立复现报告 / Independent Reproduction Report

> 请将本文件复制为 `k2/reproduction-reports/<github-handle>-<YYYY-MM-DD>.md` 并如实填写后提交 Pull Request（包括成功、失败或资源限制情况）。
> Copy this file to `k2/reproduction-reports/<github-handle>-<YYYY-MM-DD>.md`, fill in your results honestly (including successes, failures, or resource limits), and open a Pull Request.

## 基本信息 / Metadata

| 项目 / Field | 内容 / Value |
| :--- | :--- |
| **复现者 / Verifier (GitHub Handle)** | `@<github-handle>` |
| **复现日期 / Date (`YYYY-MM-DD`)** | `<YYYY-MM-DD>` |
| **验证提交 / Commit SHA** | `<40-char git commit SHA>` |
| **本地补丁 / Local Patches** | `<None / describe any local edits>` |
| **操作系统与架构 / OS & Arch** | `<e.g., Ubuntu 24.04.1 LTS x86_64 / macOS 15.x arm64>` |
| **CPU 与内存 / CPU & RAM** | `<e.g., AMD EPYC 7763 (32 cores) / 64 GiB RAM>` |
| **Lean 工具链版本 / Lean Toolchain** | `leanprover/lean4:v4.36.0` |
| **Mathlib 锁定提交 / Mathlib Pin** | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| **验证目标 / Target Package** | `k2/` (`BuchstabSwitchingK2`, pure-GRH `1 + 2`, v2) |

---

## 1. 工具链版本与校验锁核验 / Toolchain Versions & Checksum Locks

```text
$ git rev-parse HEAD
<paste 40-char commit SHA>

$ lake env lean --version
<paste output>

$ lake --version
<paste output>

$ python3 --version
<paste output>

$ md5sum -c verification/v2/CHECKSUMS.md5
<paste output>

$ sha256sum -c verification/v2/CHECKSUMS.sha256
<paste output>
```

---

## 2. 执行的命令 / Commands Executed

```bash
cd k2
lake exe cache get
lake build Challenge BuchstabSwitchingK2
lake env lean AxiomsCheckK2.lean
python3 scripts/quick_verify.py
lake env leanchecker -v BuchstabSwitchingK2.AllEvenOnePlusTwo
# 如使用了并行度限制或独立外部导出检查，请如实列出所有命令：
# e.g. lake build -j 8 Challenge BuchstabSwitchingK2
# e.g. bash comparator/run_comparator.sh
```

---

## 3. `lake build` 结果与耗时 / `lake build` Result & Wall Time

- **退出码 / Exit code:** `0`
- **构建耗时 / Wall time:** `<e.g., 42m 18s>`
- **缓存状态 / Cache status:** `<e.g., Mathlib via lake exe cache get; k2/ built from scratch>`
- **峰值内存（可选）/ Peak RAM (optional):** `<e.g., 28.4 GiB>`
- **并行度（如指定）/ Parallelism (if set):** `<default / -j N>`

```text
<paste final lines of lake build output>
```

---

## 4. `AxiomsCheckK2.lean` 与 `#print axioms` 输出 / Axiom & Definitional Alignment Output

> 核对要点：`BuchstabSwitchingK2.chen_above_4e18_pure_grh`、`BuchstabSwitchingK2.all_even_one_plus_two_pure_grh` 及所有已证明定理的 `#print axioms` 仅包含 `[propext, Classical.choice, Quot.sound]`（或 `[propext]`）；`sorryAx` 仅出现在独立挑战签名 `_root_.all_even_one_plus_two` 上。

```text
$ lake env lean AxiomsCheckK2.lean
<paste full or key #print axioms output>
```

---

## 5. `scripts/quick_verify.py` 与 `leanchecker` 输出 / Integrity Audit & Module Replay

```text
$ python3 scripts/quick_verify.py
<paste full output; confirm "QUICK VERIFICATION SUMMARY: ALL 4 CHECKS PASSED.">

$ lake env leanchecker -v BuchstabSwitchingK2.AllEvenOnePlusTwo
<paste output & exit code>
```

---

## 6. 可选：完整导出与独立外部内核检验器输出 / Optional External Export Checkers

> 如运行了 `leanexport`、`leanchecker-paranoid`、`lean4lean`、`nanoda_bin` 或 `bash comparator/run_comparator.sh`，请记录导出文件 MD5 / SHA-256、每个检查器的命令、退出码、判词与耗时；未运行或受资源限制请如实填写状态。

- **导出文件 MD5 / Export MD5:** `<d51f7116fb5fd57d542112ae83042d3c / N/A>`
- **导出文件 SHA-256 / Export SHA-256:** `<f7395d97ce50e35cc258bde2fd26be27fd5e9f1b28c65f2a3464d70417fb54af / N/A>`
- **工具 / Checker(s) used:** `<leanchecker-paranoid / lean4lean / nanoda_bin / comparator / N/A>`
- **结果与耗时 / Result & wall time:** `<PASS (Xm Ys) / OOM / Timeout / N/A>`

```text
<paste output or N/A>
```

---

## 7. 限制与备注 / Limitations & Notes

<Optional notes on environment quirks, resource limits, memory tuning, timing breakdown, or differences compared to the maintainer report.>

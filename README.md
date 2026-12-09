# The Holroyd–Talbot bound for spiders with equal arm lengths

[thriller1982](https://orcid.org/0009-0005-9968-512X)

[English article](paper/paper-en.pdf) · [中文论文](paper/paper-zh.pdf)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24990006.svg)](https://doi.org/10.5281/zenodo.24990006) · [Release v1.0.0](https://github.com/thriller1982/holroyd-talbot-uniform-spiders/releases/tag/v1.0.0)

## Scope

Let `T(m, ell)` consist of `m ≥ 1` paths of the same edge length `ell ≥ 1`, sharing just their initial vertex. Let `mu(T)` be the minimum size of a maximal independent set. For the entire non-strict range `1 ≤ r ≤ floor(mu(T)/2)`, every intersecting family of independent `r`-sets has size at most the star at **any fixed leaf**. That star is itself an intersecting family and is a largest vertex star. In the one-arm case the centre is also a leaf; at length one the permissible interval is empty.

This is not a result for unequal arm lengths or all ranks, and does not classify maximum families. The auxiliary path-forest claim has its own explicit numeric hypotheses; in particular this does not assert unrestricted critical-rank coverage for disjoint seven-vertex paths. See [the scope and priority audit](LITERATURE-AUDIT.md). The paired-endpoint layer bound used in the proof is due to [Nagy](https://arxiv.org/abs/2407.17455); the depth-8 proof keeps its two centre states in a single capacity calculation.

## Lean

The main theorem is `Uniform.graph_holroydTalbot` in [Uniform/Theorem.lean](Uniform/Theorem.lean), on a concrete finite spider graph. `Uniform.graph_leaf_star_attains` verifies that the leaf star attains the bound. `Uniform.minimumRank_exact` identifies the actual minimum over maximal independent sets. The rank interval is not a freely supplied numerical oracle. `Uniform.LeafFormula.leaf_star_formula` verifies the exact leaf-star coefficient formula in the paper.

Use Lean 4.14.0, only `Init`, `--trust=0`, and the Windows PowerShell 7 verifier:

```powershell
pwsh -NoProfile -File ./verify.ps1 -LeanBootstrap <path-to-Enter-Lean.ps1>
```

With the normal sibling math layout, the bootstrap path is detected automatically. The verifier uses a single Lean process and checks the standard-axiom whitelist, then runs an independent finite graph check (pass `-PythonExecutable` if Python is only exposed through a launcher). The finite check is not a proof of the general result.

## 中文概要

本项目证明均匀臂长蜘蛛树在全部非严格 Holroyd–Talbot 秩区间的上界，包含临界秩及任一叶。证明不涵盖不等臂长，也不刻画所有极值族。长臂中心擦除使用真实独立集换点；深度 8 的三类转移必须合算，不能分别处理。数学原稿、文献审计与 Lean 主定理分别保留，便于核对它们的结论边界。

Code and build/verification scripts: [MIT](LICENSE). Papers, mathematical prose and documentation: [CC BY 4.0](LICENSE-DOCS.md).

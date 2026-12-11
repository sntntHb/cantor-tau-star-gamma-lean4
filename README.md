# Negative Resolution Under CH of Problem 7.7 in Tsaban's Selection Principles Survey (`arXiv:math/0609601v5`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4721](https://img.shields.io/badge/unsolved--science-PR%20%234721-purple)](https://github.com/Okidoki9903/unsolved-science/pull/4721)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24990818.svg)](https://doi.org/10.5281/zenodo.24990818)
[![Verify Lean 4](https://github.com/sntntHb/cantor-tau-star-gamma-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/cantor-tau-star-gamma-lean4/actions/workflows/verify.yml)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) formalization resolving **Problem 7.7** (`source/main.tex`, Section 7.2, lines 955–957) of Boaz Tsaban, *Selection Principles and special sets of reals: Open problems* (`arXiv:math/0609601v5`, *Open Problems in Topology II*, Elsevier 2007).

> **Problem 7.7.** Does $2^{\mathbb{N}}$ satisfy $\binom{\mathrm{T}^{\ast}}{\Gamma}$?

**Answer: No (under CH; hence not provable in ZFC).** We prove `CantorTauStarGamma.cantor_not_tau_star_gamma_of_CH`: assuming the Continuum Hypothesis (CH), the countable open cover $\mathcal{U}$ consisting of all canonical minimal-depth clopen subsets of $2^{\mathbb{N}}$ of dyadic product measure at most $1/2$ is a $\mathrm{T}^{\ast}$ cover of $2^{\mathbb{N}}$ that contains no $\gamma$ subcover.

## Formalized Proof Architecture

1. **Canonical Clopen Cover (`U_isNontrivialOpenCover`, `U_isLargeCover`):** Bijective enumeration of canonical minimal-depth clopen subsets of $2^{\mathbb{N}}$ of dyadic measure $\le 1/2$, certified as an injective nontrivial large $\omega$ cover of $2^{\mathbb{N}}$.
2. **Finitary Dyadic-Density Avoidance (`U_not_hasGammaSubcover`):** Pure `Nat` dyadic-density argument (zero measure-theory imports) proving that no infinite subfamily of $\mathcal{U}$ is a $\gamma$ cover of $2^{\mathbb{N}}$.
3. **Finite-Power Compactness & Diagonalization (`compact_fin_power`, `diagonalize_countable_chain`):** Compactness of finite powers `(Fin k -> Cantor)` yields block-diagonalized large $\omega$ covers below any countable $\subseteq^{\ast}$-chain.
4. **Transfinite Recursion under CH (`cantor_not_tau_star_gamma_of_CH`):** Transfinite recursion along a CH well-ordering of $2^{\mathbb{N}}$ via `WellFounded.fix` constructs a $\subseteq^{\ast}$-linear refinement of $\{ \{n : x \in U_n\} : x \in 2^{\mathbb{N}} \}$, showing $\mathcal{U} \in \mathrm{T}^{\ast}(2^{\mathbb{N}})$.

## Repository Contents

- [`CantorTauStarGamma.lean`](CantorTauStarGamma.lean) — Standalone pure Lean `4.36.0` formalization (1,934 lines, 6 exported theorems, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- [`REPORT.md`](REPORT.md) — Complete mathematical proof, prior-art audit, and remark on generalizing CH to $\mathfrak{p} = \mathfrak{c}$.
- [`verify_all.py`](verify_all.py) — Portable stdlib-only verification script (hygiene, Lean 4 compilation and `#print axioms` audit, and finite-level combinatorial checks).

## Quick Verification

```bash
python verify_all.py
```

Expected result: exit code `0`, zero warnings, all 6 exported theorems verified with standard axioms only.

# Resolution of Problem 7.7 from Boaz Tsaban, *Selection Principles and special sets of reals: Open problems* (`ARXM-30106`)

**Verdict:** `SOLVED_PART` (Complete negative resolution under CH of Problem 7.7 in Section 7.2, `source/main.tex` lines 955–957, from the multi-problem survey `arXiv:math/0609601v5`.)

---

## 1. Target Problem Specification

In Boaz Tsaban, *Selection Principles and special sets of reals: Open problems* (`arXiv:math/0609601v5`, *Open Problems in Topology II*, Elsevier 2007), Section 7.2 (lines 942–957) defines:

- A family $Y \subseteq [\mathbb{N}]^{\aleph_0}$ is **linearly refinable** if for each $y \in Y$ there exists an infinite subset $\hat{y} \subseteq y$ such that $\hat{Y} = \{\hat{y} : y \in Y\}$ is linearly (quasi)ordered by almost-inclusion $\subseteq^{\ast}$ (meaning $A \subseteq^{\ast} B$ iff $A \setminus B$ is finite).
- A countable open cover $\mathcal{U} = \{U_n : n \in \mathbb{N}\}$ of a topological space $X$ (nontrivial, i.e., $X \notin \mathcal{U}$, enumerated without repetition) is a **large cover** if every $x \in X$ belongs to infinitely many $U_n$, and is a $\mathrm{T}^{\ast}$ cover (written $\tau^{\ast}$ cover in the survey) if it is large and the family of hitting sets $\{ \{n \in \mathbb{N} : x \in U_n\} : x \in X \}$ is linearly refinable. Let $\mathrm{T}^{\ast}$ denote the collection of all countable open $\mathrm{T}^{\ast}$ covers of $X$.
- An infinite open cover $\mathcal{V}$ of $X$ is a $\gamma$ cover ($\mathcal{V} \in \Gamma$) if every $x \in X$ belongs to all but finitely many members of $\mathcal{V}$.
- The selection principle $\binom{\mathrm{T}^{\ast}}{\Gamma}$ asserts that every member of $\mathrm{T}^{\ast}$ has a subset belonging to $\Gamma$.

After noting that every analytic space satisfies $\binom{\mathrm{T}}{\Gamma}$ in ZFC (Tsaban 1999/2000), Section 7.2 poses:

> **Problem 7.7 (`source/main.tex`, lines 955–957, citing Tsaban 2003):**
> Does $2^{\mathbb{N}}$ satisfy $\binom{\mathrm{T}^{\ast}}{\Gamma}$?

---

## 2. Prior-Art Audit (2006–December 2026)

A systematic literature audit of `arXiv:math/0609601v5` and subsequent publications (2006–2026) by Tsaban, Scheepers, Zdomskyy, Miller, Mildenberger, Shelah, Machura, Sakai, Bukovský, Szewczak, Bardyla, and Šupina established:

- Several other problems in the survey were resolved after 2006 (e.g., the Minimal Tower Problem $\mathfrak{p} = \mathfrak{t}$ and its corollary $\mathfrak{p}_{\mathfrak{p}} = \mathfrak{t}$ by Malliaris–Shelah 2013/2016; the Gerlits–Nagy $\delta$ property vs. $\binom{\Omega}{\Gamma}$ under CH by Bardyla–Šupina–Zdomskyy 2023; and the updates recorded in `v5` itself).
- For $\mathrm{T}^{\ast}$ covers specifically, Zdomskyy (2006, *A semifilter approach to selection principles II*) studied $\mathrm{U}_{\mathrm{fin}}(\mathrm{O}, \mathrm{T}^{\ast})$ and Machura–Shelah–Tsaban (2016, *The linear refinement number and selection theory*, `arXiv:1404.2239`) studied the linear refinement number $\mathfrak{lr} = \mathfrak{p}^{\ast}$, but **Problem 7.7** asking whether $2^{\mathbb{N}}$ satisfies $\binom{\mathrm{T}^{\ast}}{\Gamma}$ remained unresolved through December 2026.

---

## 3. Main Theorem and Proof

**Theorem (`CantorTauStarGamma.cantor_not_tau_star_gamma_of_CH`).**
Assuming the Continuum Hypothesis (CH), the Cantor space $2^{\mathbb{N}}$ does **not** satisfy $\binom{\mathrm{T}^{\ast}}{\Gamma}$. Specifically, the countable open cover $\mathcal{U}$ consisting of all canonical clopen subsets of $2^{\mathbb{N}}$ of dyadic product measure at most $1/2$ is a $\mathrm{T}^{\ast}$ cover of $2^{\mathbb{N}}$ that contains no $\gamma$ subcover.

In particular, assuming ZFC is consistent, ZFC does not prove that $2^{\mathbb{N}}$ satisfies $\binom{\mathrm{T}^{\ast}}{\Gamma}$, resolving Problem 7.7 in the negative.

### Proof Outline

#### Step 1. Construction of the cover $\mathcal{U}$
Let $\mathcal{U} = \{U_n : n \in \mathbb{N}\}$ be a bijective enumeration of all canonical minimal-depth clopen subsets $U \subseteq 2^{\mathbb{N}}$ of depth $d \ge 1$ and dyadic product measure $\mu(U) \le 1/2$ (i.e., represented by a Boolean vector $v \in \{0,1\}^{2^d}$ with $2 \cdot |\{k : v_k = 1\}| \le 2^d$ and $\exists k < 2^{d-1}$ with $v_k \neq v_{k + 2^{d-1}}$).

- Each $U_n$ is clopen (hence open) and proper ($\mu(U_n) \le 1/2 < 1$, so $U_n \neq 2^{\mathbb{N}}$).
- Distinct canonical codes evaluate to distinct subsets of $2^{\mathbb{N}}$, so $n \mapsto U_n$ is injective.
- $\mathcal{U}$ is a large $\omega$ cover of $2^{\mathbb{N}}$: for any finite subset $S \subseteq 2^{\mathbb{N}}$ and any $N \in \mathbb{N}$, choosing $d$ sufficiently large with $2^{d-1} > 2|S| + 1$ and placing a single extra cylinder in an unused half-index produces a valid canonical clopen set $U_n$ with $n \ge N$ and $S \subseteq U_n$.

#### Step 2. $\mathcal{U}$ has no $\gamma$ subcover (purely finitary dyadic-density proof)
Suppose for contradiction that $\mathcal{V} = \{U_{n_k} : k \in \mathbb{N}\}$ (with $n_0 < n_1 < \dots$) is a $\gamma$ subcover of $\mathcal{U}$. Set $K_m = \bigcap_{k \ge m} U_{n_k}$. Then $K_0 \subseteq K_1 \subseteq \dots$, $\bigcup_{m \in \mathbb{N}} K_m = 2^{\mathbb{N}}$, and for every $m$, $K_m \subseteq U_{n_m}$ has upper dyadic density at most $1/2$.

For any subset $P \subseteq 2^{\mathbb{N}}$, finite binary prefix $s \in \{0,1\}^{\ast}$, and relative depth $k \in \mathbb{N}$, define $c(P, s, k)$ to be the number of length $|s| + k$ cylinders extending $s$ that intersect $P$. Then $c(P, s, k) / 2^k$ is nonincreasing in $k$. We prove by induction on $d \in \mathbb{N}$ that we can construct nested prefixes $s_0 \subseteq s_1 \subseteq s_2 \subseteq \dots$ and rationals $p_d / q_d < 1$ such that $[s_{d+1}] \cap K_d = \emptyset$ and $\forall m,\, \exists k,\, c(K_m, s_d, k) \cdot q_d \le p_d \cdot 2^k$:

- At $d = 0$, take $s_0 = \emptyset$ and $p_0 / q_0 = 1/2$.
- Given $(s, p, q)$ with $\delta = q - p > 0$, since $c(K_d, s, k) / 2^k$ is nonincreasing in $[0,1]$, there exists a plateau level $a$ such that for all $b \in \mathbb{N}$,
  $$(c(K_d, s, a) \cdot 2^b - c(K_d, s, a + b)) \cdot 2q < \delta \cdot 2^{a+b}.$$
- Setting $p' = 2q - \delta < 2q = q'$, if every length $a$ extension $t$ of $s$ avoiding $K_d$ failed the $(p', q')$ bound at some $m_t$, then letting $M = \max(\{d\} \cup \{m_t\})$ and choosing $b$ so that $c(K_M, s, a + b) \cdot q \le p \cdot 2^{a+b}$ yields, by summing over all $2^a$ extensions at level $a$:
  $$c(K_d, s, a+b) \cdot 2q + (2q - \delta) \cdot 2^{a+b} \le 2p \cdot 2^{a+b} + c(K_d, s, a) \cdot 2^b \cdot 2q < c(K_d, s, a+b) \cdot 2q + (2q - \delta) \cdot 2^{a+b},$$
  a contradiction.

The limit point $x_{\lim} \in \bigcap_{d \in \mathbb{N}} [s_d]$ satisfies $x_{\lim} \notin K_d$ for every $d$, contradicting $\bigcup_{m \in \mathbb{N}} K_m = 2^{\mathbb{N}}$.

#### Step 3. Linear refinability under CH via compactness of finite powers
Assume CH, so $2^{\mathbb{N}}$ has a strict well-ordering $\prec$ in which every proper initial segment $\{y \in 2^{\mathbb{N}} : y \prec x\}$ is countable. Let $y_x = \{n \in \mathbb{N} : x \in U_n\}$.

By transfinite recursion along $\prec$, we construct subsets $A_x \subseteq \mathbb{N}$ satisfying:
1. $A_x$ indexes a large $\omega$ cover of $2^{\mathbb{N}}$ (in particular, $A_x$ is infinite);
2. $A_x \subseteq y_x$;
3. For all $y \prec x$, $A_x \subseteq^{\ast} A_y$.

At stage $x$:
- If $\{y : y \prec x\}$ is empty, set $A_x = y_x$.
- Otherwise, enumerate $\{y : y \prec x\} = \{y_0, y_1, \dots\}$. For each $k \ge 1$, the finite intersection $C_k = \bigcap_{j < k} A_{y_j}$ differs by a finite set from $A_{\max_{\prec}\{y_0,\dots,y_{k-1}\}}$, hence still indexes a large $\omega$ cover of $2^{\mathbb{N}}$.
- Using compactness of the finite power $(2^{\mathbb{N}})^k$, inductively choose strictly increasing block endpoints $0 = M_0 < M_1 < M_2 < \dots$ such that $\{U_n^k : M_{k-1} \le n < M_k \text{ and } n \in C_k\}$ covers $(2^{\mathbb{N}})^k$.
- Set $B_x = \bigcup_{k \ge 1} ([M_{k-1}, M_k) \cap C_k)$ and $A_x = B_x \cap y_x$. Then $B_x$ indexes a large $\omega$ cover of $2^{\mathbb{N}}$ with $B_x \subseteq^{\ast} A_{y_j}$ for every $j$, and intersecting with $y_x$ preserves the large $\omega$ cover property because adding a single point $x$ to any finite subset $S \subseteq 2^{\mathbb{N}}$ remains finite.

Since $\{A_x : x \in 2^{\mathbb{N}}\}$ is linearly quasiordered by $\subseteq^{\ast}$ and $A_x \subseteq y_x$ is infinite for every $x$, the hitting-set family $\{y_x : x \in 2^{\mathbb{N}}\}$ is linearly refinable. Therefore $\mathcal{U} \in \mathrm{T}^{\ast}(2^{\mathbb{N}})$ has no $\gamma$ subcover, refuting $\binom{\mathrm{T}^{\ast}}{\Gamma}$ for $2^{\mathbb{N}}$.

**Remark on weakening CH:** Using Bell's theorem, namely $\mathfrak{p} = \mathfrak{m}(\sigma\text{-centered})$, on the $\sigma$ centered Mathias-type poset with countably many compactness dense sets $D_{k,m}$, the same proof generalizes from CH to $\mathfrak{p} = \mathfrak{c}$. Whether $2^{\mathbb{N}}$ can consistently satisfy $\binom{\mathrm{T}^{\ast}}{\Gamma}$ in a model of $\neg\mathrm{CH}$ remains an open follow-up question.

---

## 4. Formal Verification and Deliverables

All deliverables live in the attack directory:

- `CantorTauStarGamma.lean`: Standalone pure Lean 4 (`v4.36.0`) formalization using `Init` only (zero external imports, zero custom axioms, zero warnings, 100% self-contained proofs of canonical clopen enumeration, compactness of `(Fin k -> Cantor)`, the pure `Nat` dyadic-density proof of `U_not_hasGammaSubcover`, countable chain diagonalization, and transfinite recursion via `WellFounded.fix`).
- `verify_all.py`: Portable stdlib-only verification script performing hygiene checks, Lean 4 compilation + axiom auditing, and independent finite-level combinatorial checks.

### Verified Command Outputs

- Lean 4 compilation (`lean CantorTauStarGamma.lean`): **exit 0**, **0 warnings**, and exact axiom audit:
  - `CantorTauStarGamma.U_isNontrivialOpenCover`: `[propext, Classical.choice, Quot.sound]`
  - `CantorTauStarGamma.U_isLargeCover`: `[propext, Classical.choice, Quot.sound]`
  - `CantorTauStarGamma.U_not_hasGammaSubcover`: `[propext, Classical.choice, Quot.sound]`
  - `CantorTauStarGamma.compact_fin_power`: `[propext, Classical.choice, Quot.sound]`
  - `CantorTauStarGamma.diagonalize_countable_chain`: `[propext, Classical.choice, Quot.sound]`
  - `CantorTauStarGamma.cantor_not_tau_star_gamma_of_CH`: `[propext, Classical.choice, Quot.sound]`
- Independent verification (`python -B verify_all.py`): **exit 0** (all hygiene, Lean compilation, axiom audit, and finite-level combinatorial checks passed).

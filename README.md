# Exact Determination of $\lambda^*_5(2, 1) = \frac{96}{125}$, Universal $\frac{1}{6 q^2}$ Breaking Across All Prime Powers $q \ge 3, d \ge 2$, and $\frac{2}{3 q^2}$ for All $q \ge 5$

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**AIRR Record:** `ARR-2026-NMCA157PRD7H3NG0` (`v1`, December 7, 2026)  
**License:** MIT (code & Lean 4 formalization) / CC-BY-4.0 (manuscript)

## Main Results

Let $\lambda^*_q(d, 1) := \lim_{n \to \infty} \max_{A \subseteq \mathbb{F}_q^n} \lambda^*_q(n, d, 1, A)$ be the asymptotic maximum fraction of affine $d$-flats meeting $A \subseteq \mathbb{F}_q^n$ in exactly $1$ point, with codimension-$d$ affine subspace benchmark $c_q(d, 0) := \prod_{i=1}^d (1 - q^{-i})$.

1. **Theorem 1 (Global Finite-$n$ Stability on $\mathbb{F}_5^n$ Lifted to $\eta_0 = \frac{328}{1000}$, ALL $d \ge 2$, Zero $5^{-n}$ Error):**
   Using the exact sharp constant $C_5 = \frac{5}{8}$ (Cycle 52), we introduce two new elementary finite-$n$ eliminations:
   - **Wrong high codimension $c = d + 1$ ($K = 4$ Transverse Pair-Hit + Non-Transverse $H(v)$):** On every transverse $d$-flat, $X_i = |F \cap A_i| \in \{0, 1\}$, so $\mathbf{1}[X = 1] \le X - \frac{1}{K - 1} \sum_{1 \le i \neq j \le K} X_i X_j$ with exact transverse pair probability $\frac{5^d - 1}{5(5^{d+1} - 1)} > \frac{24}{625}$ ($\forall d \ge 2$); a $25$-step pure rational grid eliminates $c = d + 1$, while non-transverse $d$-flats satisfy $\mathbb{P}[|F \cap A| = 1 \mid \text{non-trans}] \le \frac{r_-^{\mathrm{ub}} M_{\max}}{5} < 0.2511 < 0.7603$.
   - **Upper $3$-bucket branch at $c = d$ ($s > \frac{568}{1000}$):** On transverse $d$-flats, pairwise independence of $(X_i, X_j)$ gives $\mathrm{Var}(X \mid \text{trans}) \le \mu - \sigma_0 \mu^2$ (purely 1D in $\mu = |A|/|W|$), so Cantelli + non-transverse $H(v)$ ($\le \min(1, r_- \mu)$) + exact transverse fraction $p_{\mathrm{trans}}(n, d) \ge c_5(d, 0) > 0.7603$ eliminates $s > \frac{568}{1000}$ on a $20$-step pure rational grid, forcing $\Delta_1(A, V) < 0.504 < 0.7809 = \frac{3}{2}(2 c_5^{\mathrm{lb}} - 1)$.

2. **Theorem 2 (Three Pure-Algebraic Non-Line Cliff Engines — Zero Brute Force):**
   - **(i) Projective Tangent-Collision Slice Theorem ($\forall q, d \ge 2$):** Bonferroni-2 on $r' \in \{1, \dots, \min(r, q)\}$ off-plane points with tangent multiplicity cap $M_{\mathrm{tan}} = \min(q + 1, \max(m_\ell, q - 1))$ cuts `s0_slice(5, 5, 4, r=3, d0=2)` from $\frac{72}{155} \to \frac{51}{155}$ ($-29.2\%$) and lifts $\mathrm{drop}_{\mathrm{free}}(5, 8, 2)$ from $\frac{28}{155} \to \frac{34}{155}$ ($+21.4\%$).
   - **(ii) Hesse Non-Embeddability ($\mathrm{AG}(2, 3) \not\hookrightarrow \mathrm{AG}(2, K)$ when $\mathrm{char}(K) \neq 2$ and $-3 \notin K^2$) + Pigeonhole $n_4 = 1$ Obstruction:** The exact universal commutative-ring identity
     $$4 Q(a, x, y) = \bigl(2 a y + (a + 1) x - 2 a\bigr)^2 + 3\bigl((a - 1) x\bigr)^2$$
     forbids any incidence-preserving embedding $\mathrm{AG}(2, 3) \hookrightarrow \mathrm{AG}(2, 5)$ ($-3 \equiv 2 \notin \mathbb{F}_5^2$), and pigeonhole rules out $n_0 = 0, n_4 = 1$ ($a = 0, b = 9, \lceil 9/4 \rceil = 3, 3 \cdot 2 > 5$), forcing $N_1(S) \le 16$ for every line-free $9$-set in $\mathrm{AG}(2, 5)$ and lifting $\mathrm{drop}_{\mathrm{free}}(5, 9, 2)$ from $\frac{34}{155} \to \frac{38}{155}$ ($+11.8\%$).
   - **(iii) $2$-Parallel-Plane Dichotomy + Exhaustive Linear $(t, z)$-Duals in $\mathrm{AG}(3, q)$:** Non-$2$-plane sets satisfy max empty planes per parallel class $\le q - 3$ (boosting Greedy-Matching JBS to $N_0 \ge 5, p_1 \le \frac{16}{31}$ at $(5, 10)$ and $N_0 \ge 3, p_1 \le \frac{61}{126}$ at $(4, 8)$), while $2$-parallel-plane sets are bounded across all $5 + 4 = 9$ splits via 1-line linear $(t, z)$-duals using only $n_1 + 3 n_0 \le B(q, k)$, proving $N_1 \le 80$ at $(5, 10)$ and $N_1 \le 40 < \frac{122}{3}$ at $(4, 8)$ — lifting $\mathrm{drop}_{\mathrm{free}}(5, 10, 2)$ from $\frac{34}{155} \to \frac{44}{155}$ ($+29.4\%$) and $\mathrm{drop}_{\mathrm{free}}(4, 8, 2)$ from $\frac{47}{252} \to \frac{67}{252}$ ($+42.6\%$).

3. **Theorem 3 (Historic Exactness for $(q, d) = (5, 2)$, Universal $\frac{1}{6 q^2}$ Across All $q \ge 3, d \ge 2$, and $\frac{2}{3 q^2}$ Across All $q \ge 5, d \ge 2$):**

| Regime | Cycle 52 Bound | **Cycle 53 Bound (New)** | Improvement | Status |
| :--- | :---: | :---: | :---: | :--- |
| $q = 5, d = 2$ | $\frac{4}{5} - \frac{4}{7 \cdot 5^2}$ | **$\frac{4}{5} - \frac{4}{5 \cdot 5^2} = \frac{96}{125}$** | **$+40.0\%$** | **EXACT! ($\lambda^*_5(2, 1) = c_5(2, 0)$)** |
| $q = 5, d \ge 3$ | $\frac{4}{5} - \frac{13}{24 \cdot 5^2}$ | **$\frac{4}{5} - \frac{2}{3 \cdot 5^2} = \frac{58}{75}$** | **$+23.1\%$** | **Breaks $\frac{2}{3 q^2}$ for ALL $q \ge 5, d \ge 2$!** |
| $q = 4, d = 2$ | $\frac{3}{4} - \frac{1}{7 \cdot 4^2}$ | **$\frac{3}{4} - \frac{1}{6 \cdot 4^2} = \frac{71}{96}$** | **$+16.7\%$** | **Universal $\frac{1}{6 q^2}$ for ALL $q \ge 3, d \ge 2$!** |
| $q = 4, d \ge 3$ | $\frac{3}{4} - \frac{3}{13 \cdot 4^2}$ | **$\frac{3}{4} - \frac{19}{80 \cdot 4^2} = \frac{941}{1280}$** | **$+2.9\%$** | **Universal $\frac{19}{80 q^2}$ for ALL $q \ge 4, d \ge 3$!** |

Combined with the exact determination for all $q \ge 7$ (Cycles 48–51), **exactness at $d = 2$ is now settled for ALL prime powers $q \ge 5$** (**46 of the 48** prime powers in $[3, 151]$, leaving **only $q \in \{3, 4\}$** open at $d = 2$).

## Verification Trust Boundary & Reproduction

- **Zero-Dependency Lean 4.31.0 (`Lean4/FiniteFieldAffineStatsQ5D2/MainTheorems.lean` + `Lean4/AuditAxioms.lean`):**
  Formally proves **20 audited theorems** (`0 Mathlib`, `0 sorry`, `0 warnings`, `0 Classical.choice`, `0 Lean.ofReduceBool`, `0` hardcoded tables): the bivariate & polymorphic `OrderedCommRing` reflection engine (Theorems 1–4), the `K`-coset indicator inequality & transverse pair probability for all $d \ge 2$ (Theorem 5), the $25$-step $c = d + 1$ and $20$-step $c = d$ stability grids at $\eta_0 = \frac{328}{1000}$ (Theorems 6–7), the polymorphic Hesse cyclotomic ring identity over any `OrderedCommRing R` and pigeonhole $n_4 = 1$ obstruction (Theorems 8–9), all $5 + 4 = 9$ linear $(t, z)$-duals of the $2$-parallel-plane dichotomy (Theorems 10–11), the kernel-computed `dropC53` lifts (Theorem 12), the dual algebraic identities (Theorems 13–17), all $4$ multi-piece dual certificates (Theorems 18–19), and the `46/48` $d = 2$ census & universal $\frac{1}{6 q^2}$ hierarchy (Theorem 20). The finite-geometry and probabilistic reductions connecting these kernel-verified inequalities to subsets $A \subseteq \mathbb{F}_q^n$ are proved in the manuscript (`paper.tex` / `paper.pdf`).
- **Dual AST-Audited Zero-Float Stdlib Python Verifiers:**
  ```bash
  python3 verify_zero_float.py       # 5/5 checks + AST audit (0 floats, stdlib only)
  python3 verify_independent.py      # 4/4 independent checks + AST audit
  cd Lean4 && lake build && lake env lean AuditAxioms.lean
  ```
- **Figure Regeneration:**
  ```bash
  python3 generate_figures.py        # produces figures/fig_exact_q5_d2.pdf & .png
  ```

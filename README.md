# Elementary Full-Space Fixed-$q$ Chowla Cancellation over $\mathbb{F}_{2^r}[T]$

> **Pass 8 Lean 4.36 Complete Arbitrary-Shift Formalization Upgrade (`paper/main.tex` & `paper/main.pdf`): Lean 4.36 now verifies `1,091` headline theorems across `68` modules (`0 sorry`, standard axioms only), unconditionally formalizing the COMPLETE arbitrary-order ($L \ge 1$) and arbitrary-shift ($\mathbf{h}$) characteristic-$2$ Chowla conjecture over $\mathbb{F}_2[T]$ at explicit elementary exponent~$1$ (`Part24a1`–`Part24b2`, `+66` theorems $\to 1{,}091$ total, zero Weil/Deligne/Katz/Chebotarev), alongside `Part23a1`–`Part23c2` (Theorem 1.3(i)–(iii) & Corollary 1.4(i)–(v)), ALL FOUR Cases A–D + affine translates (`Part19a`–`Part21b`), and Theorem 1.2(i) $2^d$-hypercubes (`Part22a1`–`Part22b3`); AND Python suite (`13/13` suites passed) cross-checks general $q = 2^r$ ($r \ge 2$) and Section 7.** [Manuscript PDF](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Review and XiaoGuoKuangZhai assessment](XIAOGUO_REVIEW.md). Recent collaborative contributions add: **`Part24a1`–`Part24b2`** (`11` modules, `9,658` lines, `+66` Lean theorems $\to 1,091$ total) unconditionally formalizing `3`-step Frobenius-norm cubic phase annihilation ($3! = 6 \equiv 0 \pmod 2$), generalized $(k+1)$-step local Walsh ($\alpha = 1$), Multi-Fibre Frobenius-norm van der Corput (`prop_multifibre_vdc`), and `thm_complete_char2_chowla_slice` / `_even` / `_odd` / `_full` / `_corr` over `(ZMod 2)[X]` (closing Subsections 7.7–7.8 over $\mathbb{F}_2[T]$).

> **2026 Literature Context & Further Progress:** Over $\mathbb{Z}$, a 2026 preprint and Lean 4 release (`openai/math`, Family 007, not yet traditionally peer-reviewed) addresses the two-point ($k = 2$) ordinary-average Chowla conjecture at $O(X/(\log X)^c)$ for an unspecified $c > 0$, while higher-order ($k \ge 3$) ordinary-average Chowla over $\mathbb{Z}$ remains open. Here over $\mathbb{F}_{2^r}[T]$ (down to $q = 2$), `fq-char2-full-chowla-collapse` gives explicit elementary exponent~$1$ ($O(n^{-1}) = O(1/\log_q X)$) in Cases A–D + $2^d$-hypercubes (Subsections 5.3–5.4) and for **ALL correlation orders $L \ge 1$ and ALL pairwise distinct shifts $\mathbf{h}$** (Subsections 7.7–7.8), backed by **`1,091` Lean 4.36 theorems across `68` modules (`Parts 1–24b2`)**. **Further explorations**—generic non-parallelogram monodromy, $2$-adic automata, and uniform Selberg sieves—are also tracked in **[`fq-char2-chowla-monodromy`](https://github.com/CappuChira/fq-char2-chowla-monodromy)**.

Self-contained LaTeX manuscript, pure-stdlib Python verification suite, and a Lean 4.36 formalization of supporting algebra and main binary-field results. The main theorem concerns unconditional fixed-$q$ Chowla cancellation in characteristic $2$ for **every power of two $q = 2^r$ ($r \ge 1$), all the way down to the binary field $q = 2$**, for the shift classes specified below (achieving polynomial decay in the degree $n$). The proof uses Witt-vector algebra, finite-field character sums and generating functions.

> **Scope of the Lean artefact (read this first).** On `main`, Lean 4.36 verifies **1,091 headline theorems across 68 modules (`Parts 1–14`, `Parts 15a–15d`, `Part 16`, `Parts 17a–17h`, `Parts 18a–18c`, `Parts 19a–19b`, `Parts 20a1–20b`, `Parts 21a1–21b`, `Parts 22a1–22b3`, `Parts 23a1–23c2`, and `Parts 24a1–24b2`)** (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`; the pinned Zenodo `v1.1.1` archive holds the 73-theorem Parts 1–5 snapshot). In particular:
> - `Part15a`–`Part15d` unconditionally discharge the coset quadraticity certificate `hcos` in `Part7.theorem_1_3_i_zmod2_assembly` (`Part15d.theorem_1_3_i_zmod2_unconditional` and `Part15d.theorem_1_3_i_zmod2_sqrt_kernel_bound_unconditional`, zero `hcos`, zero `sorry`, standard axioms only);
> - `Part17a`–`Part17h` **eliminate all conditional hypotheses (`hcos`, `CRTFactorization`, `Sieve`) for full-space even-degree binary Chowla over $\mathbb{F}_2[T]$**, `Part18a` integrates the full-modulus Parseval step over $N = D_1 H$ (`-1/3+eps`), `Part18b1`–`Part18b3` prove the parity-free `5/9` local $L^1$ Walsh bound (`double_frob_simple_prime_local_l1_five_ninths`) for ALL odd and even prime degrees via a purely real-integer $G^2 = q$ and Kloosterman–Fubini proof, `Part18c` closes `-4/9 + ε` (`Part18c.theorem_1_1_full_space_even_zmod2_fourNinths`), **`Part19a`–`Part19b` deliver unconditional zero-$\varepsilon$ exponent-$1$ proofs for Case~A** (`Part19b.theorem_A_full_space_even_zmod2_expOne` / `_deg_`), **`Part20a1`–`Part20b` complete unconditional Case~B odd-degree exponent-$1$**, and **`Part21a1`–`Part21b` unconditionally formalize Cases~C--D ($h = T h_1^2$), affine translates $T \mapsto T+c$, and unified Theorem 1.1 over $\mathbb{F}_2[T]$ across ALL FOUR Cases~A--D (`Part21b.theorem_full_binary_chowla_casesAD_expOne_all_pos`, `_paper_form_`, and `theorem_all_deg_le_one_shifts_expOne_all_pos`: $\forall n \ge 1,\ |C(n, h)| \le C / n$, zero $\varepsilon$)**;
> - **`Part22a1`–`Part22b3` unconditionally formalize Theorem 1.2(i) over $\mathbb{F}_2[T]$ for ALL $2^d$-point square hypercubes ($d \ge 1$) and ALL degrees $n \ge 1$ at explicit exponent~$1$ (zero $\varepsilon$, zero Chebotarev/Weil)** (`Part22b3.theorem_1_2_i_hypercube_expOne_all_pos`, `theorem_1_2_i_hypercube_basis_expOne_all_pos`, and the `d = 2` parallelogram corollary `corollary_1_2_i_parallelogram_4pt_expOne_all_pos`); and `Part16` provides conditional assemblies for Theorem 1.2(ii). See [Lean scope](#lean-436-scope-what-is-and-is-not-certified) below.

## Plain-Language Overview

Over a finite field $\mathbb{F}_q$, the polynomial Möbius function $\mu(F)$ assigns $+1$ to a squarefree polynomial with an even number of irreducible factors, $-1$ to one with an odd number, and $0$ if $F$ has a repeated factor. The **Chowla conjecture** predicts that the signs $\mu(F)$ and $\mu(F + h)$ behave like uncorrelated fair coin flips as the degree $n = \deg F$ grows to infinity.

In odd characteristic, fixed-$q$ Chowla theorems require large fields (e.g. $q > 685{,}090\, p^2$ for twin primes in Sawin–Shusterman 2022; their Theorem 1.3 gives $k$-point Chowla for $q > p^2k^2e^2$, i.e. $q > 4e^2p^2$ at $k=2$) and sophisticated $\ell$-adic cohomology, while characteristic $2$ had previously been proved only in the opposite large-$q$ limit ($q \to \infty$ at fixed degree $n > 2$ with shifts of degree $< n$, Carmon 2015, via Berlekamp's characteristic-2 discriminant, resultant non-vanishing and character-sum estimates; see also Carmon–Rudnick 2014, Bank–Bary-Soroker–Rosenzweig 2015, and Bienvenu–Lê 2019). Klurman–Mangerel–Teräväinen (2023) prove the two-point **logarithmic** Chowla conjecture over arbitrary $\mathbb{F}_q[T]$; that is a different (logarithmically weighted) average from the unweighted fixed-degree averages proved here, and exact-degree cancellation implies the corresponding logarithmic cancellation for the covered shifts by Cesàro averaging.

Here we turn characteristic $2$ from an obstacle into an engine: every polynomial $F \in \mathbb{F}_{2^r}[T]$ splits uniquely via Frobenius as $F(T) = F_0(T)^2 + T F_1(T)^2$. Exploiting this splitting reveals:

1. **Quadratic Collapse**: Along cosets $F_0 = R + F_1 Q$, the Witt–Hensel $2$-adic discriminant collapses every **even-order $2s$-point** Möbius product $\prod_{j=1}^{2s} \mu(F_Q + h_j^2)$ into an exact $\mathbb{F}_2$-quadratic function of $Q$, enabling exact evaluation by Dickson's theorem.
2. **Double-Frobenius Cubic-Root Law & Exact Mean ($\frac{5}{9}$)**: Splitting a second time ($F_0 = A^2 + T B^2$, $F_1 = C^2 + T D^2$) localizes the $2$-point phase at every simple prime $P \parallel F_1$ to a pure cubic rational function whose $2$D Walsh–Hadamard transform is evaluated *explicitly* by counting roots of a cubic polynomial over $\mathbb{F}_{q_P}$—giving exact half-space annihilation, $|\widehat{\chi}_P(u, v)| \le 4 q_P$, and the exact mean $\mathbb{E}[g_P] \le \frac{5}{9} - \frac{1}{9q_P}$ via cubic Gauss and Jacobi sums.
3. **Full-Modulus $L^1$-Plancherel & Fibre van der Corput ($n^{-1}$)**: Full-modulus Parseval over $N = D_1 H$ treats all Cases~A--D at $O(n^{-4/9+\varepsilon})$ and hypercubes at $O(n^{-(1-c_d)+\varepsilon})$; switching to a fibrewise $q$-analogue of van der Corput's inequality (paired with the shifted local bounds $W(8)$ and $W_d$, where injectivity forces $q_P \ge 2^d$ at every good prime) lifts **every binary branch (Cases~A--D and affine translates) AND every $2^d$-point square hypercube ($d \ge 1$, even & odd $n$)** to completely elementary **$O(n^{-1})$ with zero $\varepsilon$ loss** (eliminating Chebotarev density and Weil's Riemann hypothesis).

---

## Main Proved Theorems

Let $q = 2^r$ ($r \ge 1$, **including $q = 2$**), let $\mathcal{M}_n(\mathbb{F}_q)$ denote all monic polynomials of degree $n$ ($|\mathcal{M}_n(\mathbb{F}_q)| = q^n$), and let $\mathcal{F}_{m, d}(\mathbb{F}_q) := \{F = F_0^2 + T F_1^2 \in \mathcal{M}_{2m}(\mathbb{F}_q) : \deg F_1 \le d\}$ ($|\mathcal{F}_{m, d}| = q^{m+d+1}$). **Throughout, the symbols $h_j$ denote the *square-root parameters* of the shifts**: the actual shift entering $\mu$ is $h_j^2$ (pure even) or $T\tilde h_j^2$ (pure odd). Thus the shift $h = 1$ is $h_0^2$ with $h_0 = 1$; the shift $h = T$ is $T h_1^2$ with $h_1 = 1$; and $h = T + 1$ is the affine translate $h(T + c)$ of $h = T$ with $c = 1$.

| Theorem | Family & Scope (all $q = 2^r$, down to $q = 2$) | Proved Quantitative Rate |
| :--- | :--- | :--- |
| **Theorem 1.1** | **Full $\mathcal{M}_n(\mathbb{F}_q)$ Binary Chowla (All Cases~A--D)** — even $n = 2m$ & odd $n = 2m+1$, pure even shifts $h(T) = h_0(T + c)^2$ and pure odd shifts $h(T) = (T+c)h_1(T+c)^2$ | $\dfrac{1}{q^n}\left|\sum_{F \in \mathcal{M}_n(\mathbb{F}_q)} \mu(F)\mu(F + h)\right| \le \dfrac{C(q,h)}{n} \ll_{q, h} n^{-1}$ *(no $\varepsilon$, elementary; $L^1$ route independently gives $n^{-4/9+\varepsilon}$)* |
| **Theorem 1.2(i)** | **Elementary Full $\mathcal{M}_n(\mathbb{F}_q)$ $2^d$-Hypercube & $4$-Point Parallelogram Chowla** — all $d \ge 1$, all even & odd $n \ge 1$, without Chebotarev/Weil | $\dfrac{1}{q^n}\left|\sum_{F \in \mathcal{M}_n(\mathbb{F}_q)} \prod_{v \in \mathcal{V}} \mu(F + v^2)\right| \le \dfrac{C(q,\mathcal{V})}{n} \ll_{q, \mathcal{V}} n^{-1}$ *(no $\varepsilon$, elementary)* |
| **Theorem 1.2(ii)** | **Spectral $L^1$-Plancherel Comparison Rate** ($2^d$-hypercubes, any $\mathcal{V} \subset \mathbb{F}_q[T]$; $c_2=\frac{43}{108}$, $c_3=\frac{39299}{139968}$; $c_d$ via Chebotarev) | $\dfrac{1}{q^n}\left|\sum_{F \in \mathcal{M}_n(\mathbb{F}_q)} \prod_{v \in \mathcal{V}} \mu(F + v^2)\right| \ll_{q, \mathcal{V}, \varepsilon} n^{-(1 - c_d) + \varepsilon}$ *($n^{-65/108+\varepsilon}$ for $d=2$)* |
| **Theorem 1.3(i)** | **All Even-Order $2s$-Point Chowla on $\mathcal{F}_{m, \lfloor \theta m \rfloor}(\mathbb{F}_q)$** — every $s \ge 1$, every $2s$ distinct shifts $\mathbf{h}$, every $\theta \in (\frac{1}{2}, 1)$ | $O_{q, \mathbf{h}, s}\!\left(m^{C_s}\, q^{-\min(\theta - \frac{1}{2},\, \frac{1-\theta}{2})\, m}\right)$, $C_s = \max(2, \sqrt{6s} - 1)$ |
| **Theorem 1.3(ii)** | **Polynomial-density subfamilies $\mathcal{F}_{m, m-K}(\mathbb{F}_q)$** — the family has **exact density $q^{\,1-K}$** inside $\mathcal{M}_{2m}(\mathbb{F}_q)$ | Two-term bound valid for **all** $1 \le K \le \frac{m - H_{\max}}{2}$: $O_{q,\mathbf{h},s}\!\left(m^2 q^{-(m/2-K)} + m^{\sqrt{6s}-1} q^{-K/2}\right)$. Single-term $O_{q,\mathbf{h},s}(m^{C_s} q^{-K/2})$ only for **$1 \le K \le m/3$**. Diagonal $K = \lceil(2C_s+1)\log_q m\rceil$ gives $O(m^{-1/2})$ inside $K \le m/3$ |
| **Theorem 1.3(iii)** | **Odd-shift dual** on $\mathcal{F}_{m,d}^{\mathrm{odd}}(\mathbb{F}_q)$ — identical bounds, with the transformed cosets stratified by $Q(0) \in \mathbb{F}_q$. The allowed subsets are those invariant under the **odd** coset data $(F_0,\, F_1 \bmod F_0)$ (with $F_1 \in \mathcal{M}_m(\mathbb{F}_q)$ monic of degree exactly $m$ and $\deg F_0 \le d < m$); the even-branch predicate $(F_1, F_0 \bmod F_1)$ must **not** be carried over, since $\deg F_0 < \deg F_1$ makes it vacuous | as (i)/(ii) |
| **Corollary 1.4** | **All Even Rademacher Moments & Antipodal Sign-Pattern Equidistribution** on $\mathcal{F}_{m, \lfloor \theta m \rfloor}^{\mathrm{adm}}(\mathbb{F}_q)$ for any $L \ge 1$ distinct shifts (unconditional positive density $c_q(\mathbf{h}) = \prod_P (1 - \nu_{\mathbf{h}}(P) q^{-2\deg P}) > 0$ even when $L \ge q$) | **For $L \ge 2$:** $\mathbb{E}[S_L^{2r}] = \mathbb{E}[(\sum_{j=1}^L \varepsilon_j)^{2r}] + O(m^{C_{\min(r, \lfloor L/2 \rfloor)}} q^{-\delta(\theta) m})$; every **antipodal pair** $\{\boldsymbol{\epsilon}, -\boldsymbol{\epsilon}\}$ has exact limit density $2^{-(L-1)} + O(m^{C_{\lfloor L/2 \rfloor}} q^{-\delta(\theta) m})$. **For $L = 1$** the even moments and the single antipodal-pair identity are *exact*, with the displayed error terms identically zero. **No individual-pattern limit density is claimed** (that needs the odd Fourier coefficients) |

### What is *not* claimed

* No density improvement over $q^{\,1-K}$ (an earlier "super-prime density $m^{-\ln 2 - \varepsilon}$" strengthening has been **retracted**; see Remark 4.1 of the manuscript).
* No universal sharp coset-degree cut-off (see below).
* No individual sign-pattern limit density; the antipodal-pair statement gives at least $2^{L-1}$ distinct patterns for all sufficiently large $m$, and at least one member of each pair has upper density at least $2^{-L}$.
* The single-term bound is *not* claimed on the whole range $1 \le K \le (m - H_{\max})/2$.
* The Artin–Schreier reciprocity (equation (6.1)) is stated **only in the even-degree branch**, with $\deg F_0 = m$ explicit; without that hypothesis it is false (over $\mathbb{F}_2$, $m=2, k=0, F_0=1, F_1=T^2+T+1, h_0=T$ gives a finite-place sum of $1$). It includes a closed dual local expression at simple zeros. S5 enumerates all irreducibles through the maximum input degree before checking the squarefree comparison grid. At repeated primes the closed expression can be undefined. The main theorems do not use this reciprocity.

---

## Honest Scope Boundaries

To keep claims strictly transparent, six structural boundaries remain honestly outside the Frobenius-split collapse mechanism:

1. **Mixed degree-$\ge 2$ binary shifts**: Shifts $h = h_0^2 + T h_1^2$ of degree $\ge 2$ for which no translate $h(T + c)$ is purely even or purely odd (such as $h = T^2 + T + 1$ or $h = T^2 + T$ over $\mathbb{F}_2[T]$) shift *both* $F_0$ and $F_1$, breaking the shared derivative $F' = F_1^2$. Full-space binary Chowla for mixed degree-$\ge 2$ shifts remains open.
2. **Generic non-parallelogram $4$-point / $2s$-point tuples over full $\mathcal{M}_n(\mathbb{F}_q)$**: While Theorem 1.3 establishes all even-order $2s$-point correlations with exponential saving on $\mathcal{F}_{m, \lfloor \theta m \rfloor}(\mathbb{F}_q)$, full-space $\mathcal{M}_n(\mathbb{F}_q)$ cancellation via Theorem 1.2 relies on $\mathbb{F}_2$-translation symmetry. For generic tuples lacking translation symmetry (e.g. $(0, 1, T, T^2)$ or $(0, 1, T^2, T^4)$), `nz_frac` approaches $1$ and $g_P$ is non-integer, so elementary Cauchy–Schwarz stalls at $1$ (though empirically $\mathbb{E}[g_P] \approx 0.76$–$0.77 < 1$ across all tested primes).
3. **Odd correlation order $(2s + 1)$**: Odd-*order* products retain the universal infinity-place phase $\Phi^\infty_{F_1, R}(Q)$ bit-for-bit, with ANF degree climbing to $3, 4, \dots$, blocking quadratic evaluation. (This is about the *order of the correlation*, not the parity of $\deg F$; the even/odd-degree dichotomy is fully resolved.) For $L = 1$ the full-space sum is an exact identity: $\sum_{F \in \mathcal{M}_n(\mathbb{F}_q)}\mu(F) = [u^n](1 - qu) = 0$ for every $n \ge 2$.
4. **Characteristic-$2$ binary Goldbach slices**: Along $F_0 = R + F_1 Q$, the diagonal $N_1 = F_1$ collapses $\mu(N - F_Q)$ to a delta-like support of high ANF degree, while generic $N_1 \neq F_1$ exhibits full single-point ANF degree.
5. **Verified breakdown witnesses, not sharp thresholds**: Along cosets of $F_1$ with gap $g = \deg F_1 - \max_j \deg h_j$, the infinity-place cubic monomial $q_{k-1} q_{k-2} q_{k-3}$ was observed to activate at $k = g + 10$ (even shifts) and $k = g_{\mathrm{odd}} + 8$ (odd shifts). These are **verified breakdown witnesses on the tested families** (fixed base point $Q = T^k$, a fixed list of top-bit directions, the enumerated fibres), **not** proved universal cut-offs.
6. **Hypercube constants, Chebotarev input, and per-fibre barriers**: Unconditional Theorem 1.2(i) achieves $O_{q,\mathcal{V}}(n^{-1})$ completely elementarily via $W_d$ and hypercube fibre van der Corput ($q_P \ge 2^d \implies \Pi_d \le 2^{\omega_b}$); the post-shear reduction (Lemma 5.15) and effective function-field Chebotarev density theorem enter *only* the limiting local constants $c_d$ ($d \ge 2$) of Proposition 5.16(ii) and the $L^1$-Plancherel comparison rate Theorem 1.2(ii) (Theorem 1.1 Cases~A--D and Theorem 1.2(i) do not use them). On individual prime fibres $F_1 = c_0 P$, $S(F_1; m)$ sits right at the Pólya–Vinogradov threshold with no van der Corput divisor, limiting per-fibre methods to $n^{-1}$.

For boundary #2 (generic non-parallelogram $4$-point and $2s$-point square-shift tuples) and further follow-up work, see the companion repository [`fq-char2-chowla-monodromy`](https://github.com/CappuChira/fq-char2-chowla-monodromy).

---

## Empirical Verification Census

All identities, Plancherel reductions, spectral bounds, and full-space sweeps are cross-checked against Berlekamp's algorithm (the parity of the number of irreducible factors is read off from the dimension of the Berlekamp kernel) and distinct-degree factorization in `python/`. Three **different levels of evidence** are kept strictly separate:

**(i) Proved.** The generating-function / Euler-factor identities, Dickson's rank formula, the kernel-moment bound, the half-space Parseval and integrality bounds, and the exponent arithmetic are proved in the manuscript (and, where indicated, machine-checked in Lean). Nothing below substitutes for those proofs.

**(ii) Exact rational/integer verification on stated finite populations** (0 mismatches everywhere):

- **Local $L^1$ spectra, full-modulus Parseval, & post-shear identities**: `verify_exact_walsh_and_full_parseval.py` (`86` checks, `0` mismatches in ~`6.7 s`) checks Proposition 5.2 (mean and full distribution) by brute-force Walsh transforms built from the pure cube law for $q_P = 8, \dots, 128$ (seven parameter choices, both cubic classes for even $f$) and exact enumeration of the reduced counting model for $q_P \le 1024$; the constants $c_1, c_2, c_3$ exactly; Proposition 5.16(i) and Lemma 5.15(iii)--(iv) ($\|g_P^{(2)}\|_\infty \le 8$) at $q_P \in \{16, 32, 64\}$ with shift-collision redraw (`0` skips); over $\mathbb{F}_2[T]$ Theorem 4.1 localization, the full chain $|S| \le B_1 \le B_2 \le (5.1)$ on `18` valid fibres ($\deg F_1 \le 6$ with `3` having $D_1 = T^2+T+1 \neq 1$, plus $7 \le \deg F_1 \le 9$, and `3` out-of-range controls $\deg N > L_k$); and `40` direct checks of $W(8)$, Proposition 5.7, and Lemma 5.15(iii)--(iv). Earlier sweeps over all `214` spectra satisfy $3\sum g_P \le 2q_P(q_P-1)$ with $\max \mathbb{E}[g_P] = \frac{4515}{8192}$ at $q_P = 128$.
- **Exponent-$1$ fibre van der Corput (Cases~A--D) & elementary hypercubes ($W_d$)**: `verify_exponent_one_and_hypercubes.py` (`455` exact checks, `0` mismatches in ~`18.3 s`) verifies `W(8)` and Proposition 5.7 on real $\mathbb{F}_2[T]$ Case~A fibres (`220` checks), Lemma 5.12–5.15 + `4` adversarial negative controls (`34` checks), Cases~B--D algebraic splits and `18` full fibre van der Corput chains over $\mathbb{F}_2[T]$ and $\mathbb{F}_4[T]$ (`34` checks), and $W_d$ ($d=1,2,3$), quadratic $\beta(x)$ root counts $\le 2N$, $\gamma_d = 2^{d+2}+4$, $\Pi_2 \le 2^{\omega_b}$, and `5` real $d=2$ $\mathbb{F}_2[T]$ hypercube fibres (`167` checks).
- **Odd-shift Cases C & D**: `verify_odd_shifts_caseCD.py` — `18,912` exact algebraic reductions (`8,160` over $\mathbb{F}_2$, `10,752` over $\mathbb{F}_4$, $h \in \{T, T^3\}$) and `1,650` codimension-$1$ subspace ($A(0) = a_0$) Plancherel checks.
- **Double-Frobenius & $2$D Walsh**: `0 / 2,668` localization mismatches ($\mathbb{F}_2, \mathbb{F}_4, \mathbb{F}_8$; squarefree, $P^2, P^3, P^2Q$); `0 / 1,184` exact cubic-root mismatches; `0 / 5,424` non-square shift shear mismatches; `0 / 7,080` non-monic $\mathbb{F}_4$ mismatches.
- **Quadratic collapse & rank landscape**: `0` violations of $\deg_{\mathrm{ANF}} \le 2$ across `1,250` adversarial tuples; exhaustive census over `96,660` squarefree fibres (`3,571,480` triples) and `13,992` odd-dual fibres (`567,684` triples); `0 / 3,200` polar-form mismatches; exact $M_1 = 1$ census through $d = 12$.
- **Even-order $2s$-point collapse & Rademacher moments**: `0 / 394` violations for $4$-point and $6$-point tuples; `40 / 40` bit-for-bit odd/single-point degree-$\ge 3$ matches; a finite-degree moment comparison on $\mathcal{F}_{9, 6}^{\mathrm{adm}}(\mathbb{F}_2)$ (`11,272` admissible polynomials: $M_2 = 3.007$ vs. $3$, $M_4 = 21.07$ vs. $21$, kurtosis $2.330$ vs. $2.333$).
- **Affine-subbox Plancherel & $4$-point parallelogram**: `0 / 6,151` affine-subbox Plancherel mismatches (up to boundary $h = m_B = 6$); `0 / 2,688` degree-$12$ $4$-point parallelogram mismatches.
- **R2 audit fixes**: `verify_fruit1_r2_fixes.py` re-verifies from scratch the $k=-1$ Double-Frobenius counterexample and in-domain agreement, the signed Witt discriminant and the non-zero multiplication-matrix carry block, the $\mathbb{F}_4$ non-monic $F_1 \mapsto \omega F_1$ sign flip and the corrected $a$-grouped fibre counts, the $Q(0)$-stratified Plancherel/Dickson checks for the $T$-duality, the fact that the closed dual expression is **undefined** at the repeated prime of $F_0=T^4$ (the rational differentials themselves remain well defined, both have vanishing residue at infinity, and the residue identity is not violated) together with the complete squarefree factorization grid, the separation of polar-rank vanishing from constant sign (`20 / 128` constant-sign fibres at $d=k=6$, $h_0=1$), and LaTeX/bib integrity of `paper/main.tex` and `paper/refs.bib`.
- **Exact odd-degree sweeps**: exhaustive full-space sums $\Sigma_n(h) = \sum_{F \in \mathcal{M}_n(\mathbb{F}_2)}\mu(F)\mu(F+h)$ to $n = 21$; $|\Sigma_n(1)|/\sqrt{2^n} \le 1/\sqrt{2}$ (attained at $n = 5, 7, 17$).

**(iii) Floating-point DP and fitted exponents (numerical, not proofs)**: `wave82a_full_char2_chowla_probe.py` uses floating-point DP; `wave82b_full_chowla_audit_4pt_probe.py` runs a large-degree weighted DP over a population of squarefree $M_1$ and quotes an exponent fitted at the fixed value $m = 200$. The exact generating-function DP to $m = 200$ (maximum degree $d = m - 1 = 199$) shows **agreement on the sampled finite grid** with the shape $\mathbb{E}[c^{\omega_{\le y}(M_1)}] \asymp y^{-(1-c)}$ (ratio in $[0.9391, 1.0758]$ across the $28$ $\mathbb{F}_2$ grid rows for $c = 1/\sqrt{2}$, minimum $0.9391$ at $(m, R) = (20, 8)$) and with a four-point Rankin-tail fit $13.03\,e^{-1.203 R}$ at $m = 200$, $R \in \{4, 6, 8, 10\}$ (on the broader grid the tail can vanish identically, including at $(m, R) = (20, 10)$); this is agreement on a sampled grid only, **not** a confirmation of an asymptotic, and the constants $13.03$ and $1.203$ are **fitted**.

### Exact commands, parameters, and scope of `run_all_fast.py`

```bash
# Fast smoke suite: 13 steps in parallel, < 90 s, EXIT=0 iff every subprocess exits 0
python -B -I python/run_all_fast.py

# Individual verifiers
python -B -I python/verify_exact_walsh_and_full_parseval.py
python -B -I python/verify_exponent_one_and_hypercubes.py
python -B -I python/verify_odd_shifts_caseCD.py
python -B -I python/verify_odd_order_and_mixed_slices.py
python -B -I python/verify_fruit1_r2_fixes.py

# Heavier suites NOT included in the fast runner
python -B -I python/wave82b_full_chowla_audit_4pt_probe.py s2   # reproduces Sigma_21(1) = 196
python -B -I python/wave82b_full_chowla_audit_4pt_probe.py s3
python -B -I python/wave82b_full_chowla_audit_4pt_probe.py s4
python -B -I python/wave78b_char2_rank_probe.py --section f2_census
python -B -I python/wave78b_char2_rank_probe.py --section f2_odd_dual
```

`run_all_fast.py` is deliberately a **smoke suite**: for the rank landscape it runs `wave78b_char2_rank_probe.py --section selftest` (an arithmetic self-test, *not* the exhaustive census), and for the exhaustive $\mathbb{E}[g_P]$ spectrum census it runs only suite `s1`. The smoke runner checks subprocess exit codes. For the separate rank censuses, also inspect the printed violation counters.

---

## Lean 4.36 scope: what is and is not certified

The `lean/Char2Chowla` project is built against Mathlib on `leanprover/lean4:v4.36.0`. **On `main`, Lean 4.36 verifies 902 headline theorems across 43 modules (`Parts 1–14`, `Parts 15a–15d`, `Part 16`, `Parts 17a–17h`, `Parts 18a–18c`, `Parts 19a–19b`, `Parts 20a1–20b`, and `Parts 21a1–21b`; `0 sorry`, standard axioms: `882` using `{propext, Classical.choice, Quot.sound}`, `15` using `{propext, Quot.sound}`, `5` using `{propext}`).**

| # | Module | Lean Theorem Name | Formalized Mathematical Content |
| ---: | :--- | :--- | :--- |
| 1 | `Part1QuadraticCollapse` | `frobenius_split_squarefree_iff_isCoprime` | $\operatorname{Squarefree}(F_0^2 + X F_1^2) \iff \operatorname{IsCoprime}(F_0, F_1)$ over every finite char-$2$ field |
| 2 | `Part1QuadraticCollapse` | `frobenius_split_coset_pair_squarefree` | Simultaneous squarefreeness of $F_Q$ and $F_Q + h_0^2$ along coprime cosets |
| 3 | `Part1QuadraticCollapse` | `char2_cube_third_diff_eq_zero` | Identical vanishing of $D_{u_1} D_{u_2} D_{u_3}(x \mapsto x^3)$ in any char-$2$ commutative ring |
| 4 | `Part1QuadraticCollapse` | `char2_cubic_trace_polar` | Exact polar form $\ell(c(U V^2 + U^2 V))$ of $Q \mapsto \ell(c Q^3)$ |
| 5 | `Part1QuadraticCollapse` | `char2_cubic_trace_third_diff` | Third discrete difference vanishing for $Q \mapsto \ell(c Q^3)$ |
| 6 | `Part1QuadraticCollapse` | `char2_hensel_derivative_identity` | $F_1 F_1' + G' = (R')^2 + (F_1')^2(Q^2 + X) + F_1^2 (Q')^2$ in char-$2$ $K[X]$ |
| 7 | `Part1QuadraticCollapse` | `dickson_char_sum_exact` | Complete Dickson theorem: even symplectic rank $2\rho$ and $|\sum_x (-1)^{q(x)}| \in \{0, 2^{N - \rho}\}$ |
| 8 | `Part1QuadraticCollapse` | `symplectic_rank_lower_bound` | $\dim(V) - \dim(V \cap \Phi^{-1}(W)) \ge 2\dim(V) - \dim(A) - \dim(\ker \Phi)$ |
| 9 | `Part2DoubleFrobenius` | `double_frobenius_derivative` | $(A^2 + X B^2)' = B^2$ (derivative independent of $A$) |
| 10 | `Part2DoubleFrobenius` | `four_way_frobenius_expansion` | $(A^2 + X B^2)^2 + X(C^2 + X D^2)^2 = A^4 + X^2 B^4 + X C^4 + X^3 D^4$ |
| 11 | `Part2DoubleFrobenius` | `double_frobenius_congruence_lift` | $P^e \mid (A_1 - A_2), (B_1 - B_2) \implies P^{2e} \mid (F_{0,1} - F_{0,2}), (F'_{0,1} - F'_{0,2})$ |
| 12 | `Part2DoubleFrobenius` | `double_frobenius_perfect_square_collapse` | $B^6(A^2 + X B^2) + (X B^6 + X^2 B^2 D^4) B^2 = (A B^3 + X B^2 D^2)^2$ |
| 13 | `Part2DoubleFrobenius` | `double_frobenius_recip_numerator` | $X^2 D^6(C^2 + X D^2) + X^3 D^8 = X^2 C^2 D^6$ (reciprocity numerator collapse) |
| 14 | `Part2DoubleFrobenius` | `frobenius_split_shift_T_plus_one` | Exact $T \mapsto T + 1$ Frobenius-split automorphism identity |
| 15 | `Part2DoubleFrobenius` | `f2_linear_coprime_obstruction` | Universal $3/4$ linear-factor coprimality vanishing over $\mathbb{F}_2[X]$ |
| 16 | `Part2DoubleFrobenius` | `exact_2d_walsh_master_identity` | Elementary exact $2$D Walsh–Hadamard cubic-root evaluation over every finite char-$2$ field |
| 17 | `Part2DoubleFrobenius` | `exact_2d_walsh_trace_one_vanish` | Exact half-space annihilation $\operatorname{Tr}(\eta u) = 1 \implies \widehat{\chi}(u, v) = 0$ |
| 18 | `Part2DoubleFrobenius` | `exact_2d_walsh_abs_le_four_card` | Sharp elementary uniform bound $|\widehat{\chi}(u, v)| \le 4 |E|$ (zero cohomology) |
| 19 | `Part2DoubleFrobenius` | `crt_2d_walsh_factorization` | Multiplicative CRT factorization of $2$D Walsh transforms across finite ring products |
| 20 | `Part2DoubleFrobenius` | `routeB_exponent_budget` | Bilinear exponent-budget identity $(d_2 - d_1) + (m - 2 d_2) = k$ and $\min \le k/2$ |
| 21 | `Part3EvenOrders2s` | `even_sum_universal_cancel` | $\sum_{j : \mathrm{Fin}(2s)} (U + \Delta_j) = \sum_j \Delta_j$ in any exponent-$2$ additive group |
| 22 | `Part3EvenOrders2s` | `odd_sum_universal_retain` | $\sum_{j : \mathrm{Fin}(2s+1)} (U + \Delta_j) = U + \sum_j \Delta_j$ (exact parity dichotomy) |
| 23 | `Part3EvenOrders2s` | `even_sum_cubic_trace_polar` | Exact polar form $\ell((\sum_j c_j)(U V^2 + U^2 V))$ of $2s$-point cubic trace forms |
| 24 | `Part3EvenOrders2s` | `even_sum_cubic_trace_third_diff` | Third discrete difference vanishing for $2s$-point cubic trace sums |
| 25 | `Part3EvenOrders2s` | `even_sum_polar_alternating_bilinear` | Alternating, symmetric, and biadditive proof for the $2s$-point polar form |
| 26 | `Part3EvenOrders2s` | `pfCleared_ne_zero` | Non-vanishing of $P_c(X) = N_{\mathbf{h}}(X) - c D_{\mathbf{h}}(X)$ for every $c \in K$ (including $c = 0$) |
| 27 | `Part3EvenOrders2s` | `pfCleared_natDegree_le` | Degree bound $\deg P_c \le m$ |
| 28 | `Part3EvenOrders2s` | `partial_fraction_root_card_le_2s` | At most $2s$ non-pole roots $r \in K$ of $\sum_{j=1}^{2s} (r + h_j)^{-1} = c$ |
| 29 | `Part3EvenOrders2s` | `partial_fraction_zero_root_card_le` | At most $2s - 1$ non-pole roots at $c = 0$ over any field $K$ (strengthened to $2s - 2$ in char $2$ by `Part5`) |
| 30 | `Part3EvenOrders2s` | `oddSupport_card_even` | Even-length tuple $f : \mathrm{Fin}(2r) \to \mathrm{Fin}\, L$ has even odd-multiplicity support |
| 31 | `Part3EvenOrders2s` | `prod_eq_prod_oddSupport` | Monomial reduction $\prod_t x_{f(t)} = \prod_{i \in \mathrm{oddSupport}(f)} x_i$ when $x_i^2 = 1$ |
| 32 | `Part3EvenOrders2s` | `even_power_sign_expansion` | $(\sum_i x_i)^{2r} = a_{L,r}(\emptyset) + \sum_{|S|\text{ even} \ge 2} a_{L,r}(S) \prod_{i \in S} x_i$ |
| 33 | `Part3EvenOrders2s` | `rademacher_even_moment_sum` | $\sum_\varepsilon (\sum_i \mathrm{radSign}(\varepsilon_i))^{2r} = 2^L a_{L,r}(\emptyset)$ |
| 34 | `Part3EvenOrders2s` | `even_moment_minus_rademacher_eq_even_correlations` | Subtracting the Rademacher $2r$-th moment leaves a linear combination of even correlations |
| 35 | `Part3EvenOrders2s` | `antipodal_sign_pattern_fourier` | Exact Fourier indicator $\sum_{|S|\text{ even}} \prod_{i \in S} y_i = 2^{L-1} \mathbf{1}[y \equiv \pm 1]$ |
| 36 | `Part4FullSpaceL1` | `half_space_cauchy_schwarz_l1_bound` | Integer half-space Cauchy–Schwarz: $2(\sum |W|)^2 \le |X| \sum W^2$ ($\mathbb{E}[g_P] < 1/\sqrt{2}$) |
| 37 | `Part4FullSpaceL1` | `half_space_parseval_normalized` | Normalized $L^2$ half-space Parseval bound $2(\sum |W|)^2 \le |X|^2 q^2$ |
| 38 | `Part4FullSpaceL1` | `half_space_integrality_two_thirds_bound` | Integrality-sharpened bound $3\sum |g| \le \sum g^2 + |X|$ ($\mathbb{E}[g_P] \le \frac{2}{3}(1 - q_P^{-1})$) |
| 39 | `Part4FullSpaceL1` | `translation_invariant_walsh_annihilation` | Universal $1$-line half-/quarter-/$2^{-d}$-space annihilation from translation invariance |
| 40 | `Part4FullSpaceL1` | `char2_general_shift_shear_cancel` | Exact char-$2$ shear cancellation reducing all non-square $h_0$ to the pure-square cubic law |
| 41 | `Part4FullSpaceL1` | `surjective_addMonoidHom_fiber_average` | Uniform fiber averaging $|Q|\sum_u \varphi(f(u)) = |U|\sum_q \varphi(q)$ |
| 42 | `Part4FullSpaceL1` | `surjective_crt_product_average` | Multiplicative CRT product factorization over surjective additive homomorphisms |
| 43 | `Part4FullSpaceL1` | `d1_d2_plancherel_l1_product_bound` | Full $D_1 D_2$ rational $L^1$ Plancherel product bound $\le |U| B^{|D_2|} c^{|D_1|}$ |
| 44 | `Part4FullSpaceL1` | `affine_subbox_codimension_and_h_cancellation` | Exact codimension invariance, prefactor $q^{d-h}$, and global $q^{+h/2}$ cancellation |
| 45 | `Part4FullSpaceL1` | `exponent_balancing_core` | Exact $h^*$ balancing yielding $\frac{1}{6}$ (integrality), $\frac{1}{4}$ ($4$-pt), and $> \frac{29}{200}$ (CS) |
| 46 | `Part4FullSpaceL1` | `generating_function_euler_factor_identity` | Algebraic Euler-factor identity $(1 - (1-c)t)/(1-t) = 1 + ct/(1-t)$ |
| 47 | `Part4FullSpaceL1` | `odd_degree_monic_and_natDegree` | Monicity and exact odd degree $2m + 1$ of $F_0^2 + X F_1^2$ |
| 48 | `Part4FullSpaceL1` | `odd_degree_deriv_coeff_top` | Odd-degree derivative: **coefficient at degree $2m$, with all higher coefficients zero**, equal to $2m + 1$ (so the Hensel infinity factor is the constant $2$-adic unit $B(T) = 2m + 1$) |
| 49 | `Part4FullSpaceL1` | `odd_degree_box_dimensions` | Exact odd-degree box dimensions $m_A = \lfloor m/2 \rfloor + 1, m_B = \lceil m/2 \rceil$ |
| 50 | `Part4FullSpaceL1` | `char2_frobenius_split_squarefree_iff_isCoprime` | Perfect-field char-$2$ squarefreeness coprime criterion for both $\mathcal{M}_{2m}$ and $\mathcal{M}_{2m+1}$ |
| 51–73 | `Part5Char2PolyBridge` | see `lean/Char2Chowla/AxiomsCheck.lean` | Polynomial Möbius on $(\mathbb{Z}/2\mathbb{Z})[X]$; `Fintype` for $\mathcal{M}_n(\mathbb{F}_2)$ and $|\mathcal{M}_n(\mathbb{F}_2)| = 2^n$; existence **and uniqueness** of the Frobenius split $F = F_0^2 + X F_1^2$; char-$2$ strengthening of the $c=0$ partial-fraction degree bound to $2s-2$ (for shift parameters of degree $\le 1$, which is automatic in the application); signed Witt–Hensel phase $(-1)^m(1+2m) \equiv 1 \pmod 4$ for all $m$ and failure of the unsigned factor for odd $m$; the exact $K \le m/3$ exponent comparison; the monic degree-$2m$ correspondence (even branch), the **degree-$2m+1$** odd guard — which certifies the *degree* of the split polynomial only, and does not assert the full odd Frobenius split — and the $1 \le k \le d - \deg h_0$ window |
| 74–91 | `Part6StickelbergerDalens` | see `lean/Char2Chowla/AxiomsCheck.lean` | Vandermonde determinant parity split, odd-lift discriminant invariance modulo $8$, Frobenius-cycle Dalén invariant (non-vacuously realized over $(\mathbb{Z}/2\mathbb{Z})[X]/(X^2+X+1)$), prime-factor Dalén additivity, and Stickelberger–Dalén parity bridge directly onto `UniqueFactorizationMonoid.moebius` over $(\mathbb{Z}/2\mathbb{Z})[X]$ (18 headline theorems) |
| 92–99 | `Part7EndToEndCosetChowla` | see `lean/Char2Chowla/AxiomsCheck.lean` | Coprime-coset squarefreeness and off-coset Möbius vanishing, Weyl-differencing Dickson upper bound, exact Frobenius-split family cardinality $2^{m+d+1}$, coset decomposition handling $F_1 = 0$, end-to-end coset Chowla assembly (parameterized by explicit per-coset quadratic collapse `hcos`), and exact $m=1, d=0, h_0=1$ verification (8 headline theorems) |
| 100–115 | `Part8WittHenselMod8` | see `lean/Char2Chowla/AxiomsCheck.lean` | $\mathbb{Z}[X]$ Frobenius-split derivative lift, Hensel modulo-$8$ factorization existence and shift invariance, signed vs. unsigned infinity-phase mod-$4$ congruence, $\det(I + 2X + 4Y) \bmod 8$ via principal minors/`charpoly`, block-lower-triangular trace and $e_2$ over $\mathbb{Z}/2\mathbb{Z}$, char-$2$ exact-differential cancellations, and $P^{e+1} \mid (F_1')^3$ for squarefull factors (16 headline theorems) |
| 116–137 | `Part9KernelMomentAndFullSpace` | see `lean/Char2Chowla/AxiomsCheck.lean` | Kernel-moment degree exponent and divisor-moment domination, squarefull pair degree counts, Dickson Cauchy–Schwarz assembly, Rankin prime-sum tail, `V2` parallelogram moments and hypercube Parseval $L^1$ bound, full-space exponent balancing (22 theorems) |
| 138–164 | `Part10StickelbergerResultantBridge` | see `lean/Char2Chowla/AxiomsCheck.lean` | Companion-matrix resultant `polyRes`, mod-$N$ reduction invariance, multiplicativity and swap identities, oddness under mod-$2$ coprimality, and Stickelberger–Swan mod-$8$ factorization bridge (27 theorems) |
| 165–208 | `Part11EulerTraceAndResidueCollapse` | see `lean/Char2Chowla/AxiomsCheck.lean` | Companion-matrix Euler trace formula `euler_trace_formula_companion`, `resInf`, char-$2$ exact-differential vanishing, partial-fraction residue sum, `finitePlaceCubic`, and Step 3 finite-place quadratic collapse (44 theorems) |
| 209–274 | `Part12DoubleFrobeniusAndCRTPlancherel` | see `lean/Char2Chowla/AxiomsCheck.lean` | Residue trace pairing orthogonal complements $U_H^\perp$ / $U_{T,H}^\perp$ and exact $q^{2h}$ Plancherel prefactor cancellation, surjective CRT frequency projection & uniform-fibre $L^1$ average, Double-Frobenius Euler trace split, IBP square identity, pure-cube Artin–Schreier law, and higher-multiplicity divisibility (66 theorems) |
| 275–293 | `Part13StickelbergerMod8Unconditional` | see `lean/Char2Chowla/AxiomsCheck.lean` | Unconditional Stickelberger–Swan–Dalén theorem modulo $8$ over $\mathbb{Z}[X]$ via universal Vandermonde symmetric splitting (`MvPolynomial.esymmAlgEquiv`), mod-$8$ lift invariance, `AdjoinRoot p` Frobenius cycle, and `stickelberger_moebius_from_signedDisc_mod8` (19 theorems) |
| 294–299 | `Part14SmoothFactorAndFourRegionAssembly` | see `lean/Char2Chowla/AxiomsCheck.lean` | Weighted smooth-factor average (Lemma 5.2), Rankin smooth squarefree tail (Lemma 5.3), deterministic Regions I–IV error budget, and Theorem 1.1 / 1.2 asymptotic exponent balancing ($-1/6 + \varepsilon$ and $-1/4 + \varepsilon$) with Case C/D box normalization (6 headline theorems) |
| 300–342 | `Part15aMod8HenselAndInfCancel` | see `lean/Char2Chowla/AxiomsCheck.lean` | Mod-8 Hensel splitting, companion-matrix band induction (`e2Mat`), shift invariance, infinity-place resultant cancellation, and `coset_signedDisc_prod_eq_finite_place_mod8` (43 theorems) |
| 343–364 | `Part15bFinitePlaceEulerCollapse` | see `lean/Char2Chowla/AxiomsCheck.lean` | Pure `(ZMod 2)[X]` polynomial-derivative collapse of the finite-place Euler trace (`resInf_derivative_sq_zmod2`, `resInf_Ndeg3`, `finite_place_trace_cubic_polar`), coset parametrization (`cosetF0`/`cosetF0h`), polar alternating rank lower bound, and bridged coset quadraticity (22 theorems) |
| 365–366 | `Part15cEulerFactorBridge` | see `lean/Char2Chowla/AxiomsCheck.lean` | Explicit integer companion-matrix norm lift, integer Euler trace, and `polyRes`-multiplicativity `charpoly` square identity discharging `finite_place_euler_factor_bridge` and unconditional `finite_place_polyRes_mod8_quadratic_coset` (2 theorems) |
| 367–376 | `Part15dUnconditionalCosetChowla` | see `lean/Char2Chowla/AxiomsCheck.lean` | Canonical coprime-inverse polar weight & symplectic half-rank, unconditional alternating rank parity, complete elimination of `hcos` (`theorem_1_3_i_zmod2_unconditional`), and Dickson radical-size rewrite `theorem_1_3_i_zmod2_sqrt_kernel_bound_unconditional` (10 theorems) |
| 377–413 | `Part16EndToEndFullSpaceChowla` | see `lean/Char2Chowla/AxiomsCheck.lean` | End-to-end Frobenius box bijection `frobSplitEquiv`, deterministic four-region full-space partition (`full_space_four_region_partition`), Region IV CRT-Plancherel fibre bound (`region_IV_crt_plancherel_fiber_bound`), Theorem 1.1 even & odd degree assemblies (`-1/6+\varepsilon`), and Theorem 1.2 4-point parallelogram assembly (`-1/4+\varepsilon`) (37 theorems) |
| 414–481 | `Part17aPolyStratificationAndCounting` | see `lean/Char2Chowla/AxiomsCheck.lean` | Polynomial UFD normalization rigidity, canonical `eq_sqfreePart_mul_sqfullPart` / `sqfree_sqfull_unique`, unconditional $I_2$ bounds, unconditional Rankin tail (Lemma 5.3) & smooth-factor average (Lemma 5.2), `sqfull_monic_card_bound`, and unconditional `region_I_real_bound` / `region_II_real_bound` (68 theorems) |
| 482–513 | `Part17bDoubleFrobeniusLocalPhase` | see `lean/Char2Chowla/AxiomsCheck.lean` | Pure `(ZMod 2)[X]` `resInf` CRT splitting, `trE` / `trE_sq`, Theorem 6.1(i) `double_frob_simple_prime_pure_cube`, 2D Walsh–Parseval, unconditional `double_frob_simple_prime_local_l1_two_thirds` ($\le 2/3$), and `ZMod 8 -> ZMod 2` Euler arithmetic (32 theorems) |
| 514–581 | `Part17cDoubleFrobeniusGlobalBridge` | see `lean/Char2Chowla/AxiomsCheck.lean` | General-shift involution shear (`chiPfield_eq_shear`, `walsh_chiP_l1_two_thirds`), char-2 integration by parts (`resInf_mul_deriv_sq_eq_resInf_deriv`, `resInf_sq_eq_trE`), `phiDF_crt_split`, `phiH_modByMonic`, and `squarefree_frob_iff_isCoprime` (68 theorems) |
| 582–610 | `Part17dRegionIIIRegionIVAndFullSpaceUnconditional` | see `lean/Char2Chowla/AxiomsCheck.lean` | Frobenius box bijection `boxFrobeniusSplitEquiv`, `orth_complement_degreeLT`, unconditional `region_III_real_bound`, and full 2D `resChar` Fourier inversion engine on `degreeLT (deg M)` (29 theorems) |
| 611–644 | `Part17eRegionIVAndTheorem11Assembly` | see `lean/Char2Chowla/AxiomsCheck.lean` | CRT two-factor bijection `crtTwoEquiv`, inductive CRT 2D Walsh product factorization `crt_product_walsh_factorization`, and `crt_walsh_l1_sum` (34 theorems) |
| 645–672 | `Part17fGlobalPhaseClosure` | see `lean/Char2Chowla/AxiomsCheck.lean` | Char-2 square-inverse pure-cube closure `phiP_eq_localPhiSimple`, `finTrace_eq_phiDF` (`W = V + F_1 q V^2`), `muZMod2_prod_eq_phiDF`, and **unconditional `exists_double_frob_crt_factorization`** (`DoubleFrobCRTFactorizationProp`) (28 theorems) |
| 673–700 | `Part17gRegionIVAndTheorem11Final` | see `lean/Char2Chowla/AxiomsCheck.lean` | `cosetEquiv` & constant-fibre CRT sum lemmas, partial 2D Fourier inversion, `region_IV_fiber_plancherel_bound`, `region_III_real_bound_cutoff_R`, and `region_IV_stratum_bound` / `region_IV_real_bound` (28 theorems) |
| 701–717 | `Part17hUnconditionalTheorem11Closure` | see `lean/Char2Chowla/AxiomsCheck.lean` | Deterministic 5-way Frobenius decomposition `four_region_full_space_even_decomposition` and **unconditional, zero-extra-hypothesis full-space even-degree Theorem 1.1** (`theorem_1_1_full_space_even_zmod2_unconditional`, `theorem_1_1_full_space_even_deg_zmod2_unconditional`: $O_{h_0,\varepsilon}(n^{-1/6+\varepsilon})$ over $\mathbb{F}_2[T]$) (17 theorems) |
| 718–730 | `Part18aFullModulusParsevalOneThird` | see `lean/Char2Chowla/AxiomsCheck.lean` | Full-modulus Parseval over $N = D_1 H$ (`sum_abs_localWalsh_le_cube`, `region_IV_fiber_plancherel_bound_fullModulus`, shifted cutoff $L_k - h_*$ with $h_* = m/8$) upgrading **unconditional zero-extra-hypothesis even-degree Theorem 1.1** (`theorem_1_1_full_space_even_zmod2_oneThird`, `_deg_`, `_two_m`) from $n^{-1/6+\varepsilon}$ to **$O_{h_0,\varepsilon}(n^{-1/3+\varepsilon})$** over $\mathbb{F}_2[T]$ (13 theorems) |
| 731–747 | `Part18b1OddDegFiveNinths` | see `lean/Char2Chowla/AxiomsCheck.lean` | `54`-scaled $\{0,1,3\}^2$ moment reduction (`sum_phi54_eq_moments_lines`, `sum_phi_le_five_ninths_lines`) and exact root-pair classification ($S_{20}, S_{21}, N_{b,c}$) over $\mathbb{F}_{2^f}$ (17 theorems) |
| 748–763 | `Part18b2OddDegFiveNinthsComplete` | see `lean/Char2Chowla/AxiomsCheck.lean` | Parity-free exact $2$-to-$1$ Walsh-to-$\varphi$ bridge (`sum_abs_walsh_eq_q_mul_sum_phi`) and odd-degree Route B fourth-moment bound (`S_{22} \ge q^2 - 6q`), proving `double_frob_simple_prime_local_l1_five_ninths_odd_deg` and `sum_abs_localWalsh_five_ninths_odd_deg <= (5/9)*2^(3*deg P)` (16 theorems) |
| 764–776 | `Part18b3EvenDegFiveNinths` | see `lean/Char2Chowla/AxiomsCheck.lean` | 100% real-integer even-degree `(O4)` proof ($G^2 = q$, `six_lineDefect_even`, `nine_cycCount_eq`, Kloosterman–Fubini `twelve_Mcount_closed_form`, `nine_sum_phi_even_exact <= 5q^2 - q`) uniting odd & even degrees into **parity-free** `double_frob_simple_prime_local_l1_five_ninths` and `sum_abs_localWalsh_five_ninths` (13 theorems) |
| 777–784 | `Part18cFourNinthsTheorem` | see `lean/Char2Chowla/AxiomsCheck.lean` | Plugs `Part18b3`'s parity-free `5/9` local $L^1$ bound into `Part18a`'s full-modulus Parseval + 5-region decomposition, delivering **unconditional zero-extra-hypothesis even-degree Theorem 1.1** (`theorem_1_1_full_space_even_zmod2_fourNinths`, `_deg_`, `_two_m`) at **$O_{h_0,\varepsilon}(n^{-4/9+\varepsilon})$** over $\mathbb{F}_2[T]$ (8 theorems) |
| 785–812 | `Part19aW8LocalBound` | see `lean/Char2Chowla/AxiomsCheck.lean` | Formalizes Lemma `W(8)` (`walshShift_abs_le_four_card`, `walshShift_abs_le_eight_card`, `card_linAdj_cubic_le_twelve`, `abs_localWalsh_chiPShift_le_eight`) uniformly over every char-2 finite field (28 theorems) |
| 813–822 | `Part19b1FibreVdCProp3` | see `lean/Char2Chowla/AxiomsCheck.lean` | Fibre van der Corput inequality (`fibre_vdc_cauchy_schwarz`, `abs_corrSum_le_w8`, `card_badShift_fiber_le`, `proposition_3_fibre_vdc_sq`) and divisor moment bound `sum_five_pow_omega_monicDeg` at $z = 5$ (10 theorems) |
| 823–826 | `Part19bFibreVdCExponentOne` | see `lean/Char2Chowla/AxiomsCheck.lean` | Good-fibre trichotomy and Section 5 assembly proving **unconditional exponent-$1$ Case A Theorem 1.1 over $\mathbb{F}_2[T]$ with ZERO $\varepsilon$** (`theorem_A_full_space_even_zmod2_expOne <= C/m` & `theorem_A_full_space_even_deg_zmod2_expOne <= C/(2m)`) (4 theorems) |
| 827–833 | `Part20a1OddLocalization` | see `lean/Char2Chowla/AxiomsCheck.lean` | Odd-degree Hensel constant-unit cancellation (`odd_henselB_eq`), finite-place Euler bridge via $F_0 \mapsto F_0 + F_1^6$, and canonical odd-degree Double-Frobenius CRT factorization on $V_{m+1}$ (`odd_box_factorization_canonical`) (7 theorems) |
| 834–839 | `Part20a2OddFibreVdC` | see `lean/Char2Chowla/AxiomsCheck.lean` | Odd-degree fibre van der Corput on $U' = V_{\lfloor m/2 \rfloor + 1} \times V_{\lceil m/2 \rceil}$ via $W(8)$ (`odd_fibre_vdc_cauchy_schwarz`, `abs_oddCorrSum_le_w8`, `proposition_odd_fibre_vdc_sq`, `proposition_odd_fibre_vdc`) (6 theorems) |
| 840–847 | `Part20bCaseBAndAllDegExpOne` | see `lean/Char2Chowla/AxiomsCheck.lean` | Odd-degree good-fibre trichotomy & Region II closure delivering **unconditional exponent-$1$ Case B** (`theorem_B_full_space_odd_deg_zmod2_expOne`) and **combined all-degree square-shift Theorem 1.1 over $\mathbb{F}_2[T]$** (`theorem_all_degree_square_shift_zmod2_expOne_all_pos`: $\forall n \ge 1,\ |C(n, h_0^2)| \le C / n$, NO $\varepsilon$) (8 theorems) |
| 848–863 | `Part21a1RestrictedBoxAndCompletion` | see `lean/Char2Chowla/AxiomsCheck.lean` | $T$-restricted boxes $U_T, U'_T$, $X$-twisted Walsh change-of-variables (`walsh2_mul_X_eq`), and $W(8)$ restricted Fourier completion (`abs_resCorrSum_le_w8`) (16 theorems) |
| 864–868 | `Part21a2RestrictedVdC` | see `lean/Char2Chowla/AxiomsCheck.lean` | Unified bad-shift counting and unconditional Proposition `prop:vdc-restricted` (i) even & (ii) odd restricted fibre VdC bounds (5 theorems) |
| 869–877 | `Part21a3RestrictedEvenL1` | see `lean/Char2Chowla/AxiomsCheck.lean` | Abstract even-degree fibre $L^1$ assembly (`even_fibre_l1_assembly_expOne`), `caseA_even_fibre_l1_expOne_all_pos`, and even `cor:restricted-L1` (`corollary_restricted_even_l1_expOne`, all $m \ge 1$) (9 theorems) |
| 878–879 | `Part21a4RestrictedOddL1` | see `lean/Char2Chowla/AxiomsCheck.lean` | Odd $T$-restricted `cor:restricted-L1` (`corollary_restricted_odd_l1_expOne`) and Case B all-$m \ge 1$ `L^1` fibre bound (`caseB_odd_fibre_l1_expOne_all_pos`) (2 theorems) |
| 880–902 | `Part21bCasesCDAndAffineExpOne` | see `lean/Char2Chowla/AxiomsCheck.lean` | Unconditional Cases~C--D ($h = T h_1^2$), $\mu$-preserving affine translation involution $T \mapsto T+c$, unified **Theorem 1.1 across all Cases~A--D & translates** (`theorem_full_binary_chowla_casesAD_expOne_all_pos`, `_paper_form_`), and all nonzero degree-$\le 1$ shifts $h \in \{1, T, T+1\}$ (`theorem_all_deg_le_one_shifts_expOne_all_pos`, all $n \ge 1$, NO $\varepsilon$) (23 theorems) |
| 903–919 | `Part22a1HypercubeLocalChar` | see `lean/Char2Chowla/AxiomsCheck.lean` | $d$-dim subspace $V \le (\mathbb{Z}/2\mathbb{Z})[X]$, `fullSpaceHypercubeCorr`, good-prime $2^d \le q_P$, `lem:hypercube-char`, and even/odd box factorizations (17 theorems) |
| 920–933 | `Part22a2PowerSumsAndPostShear` | see `lean/Char2Chowla/AxiomsCheck.lean` | $L_V(X)$, `lem:power-sums`, linearized interpolant $\lambda_V$, trace adjoints, `lem:sheared-cube`, root bound $\le 3\cdot 2^d$, and `lem:post-shear` closed form & $L^\infty \le 2^{d+1}q_P$ (14 theorems) |
| 934–938 | `Part22a3ShiftedHypercubeWd` | see `lean/Char2Chowla/AxiomsCheck.lean` | Shifted hypercube bound `lem:Wd` parts (a)/(b)/(c) and polynomial-ring lift `abs_localWalsh_chiPHyperShift_le <= 2^{d+2} q_P` (5 theorems) |
| 939–948 | `Part22b1HypercubeFibreVdC` | see `lean/Char2Chowla/AxiomsCheck.lean` | Hypercube VdC constants $A_d, C_d, K_d, \gamma_d$, general-$K$ divisor moment, $\Pi_d \le 2^{\omega_b}$ from $2^d \le q_P$, and even/odd `prop:vdc-hyper` (10 theorems) |
| 949–951 | `Part22b2HypercubeEvenAssembly` | see `lean/Char2Chowla/AxiomsCheck.lean` | $d$-dependent cutoffs, general good-fibre trichotomy, and even-degree hypercube $L^1$ exponent-$1$ assembly (`even_hypercube_l1_expOne`, NO $\varepsilon$) (3 theorems) |
| 952–957 | `Part22b3HypercubeOddAndTheorem12` | see `lean/Char2Chowla/AxiomsCheck.lean` | Odd-degree hypercube $L^1$, unified **Theorem 1.2(i) all $2^d$-point hypercubes** (`theorem_1_2_i_hypercube_expOne_all_pos`, `_basis_`, all $d \ge 1$, all $n \ge 1$, NO $\varepsilon$, NO Chebotarev/Weil), and $d=2$ 4-pt square parallelogram corollary (`corollary_1_2_i_parallelogram_4pt_expOne_all_pos`) (6 theorems) |
| 958–1025 | `Part23a1`–`Part23c2` (`8` modules) | see `lean/Char2Chowla/AxiomsCheck.lean` | Unconditional **Theorem 1.3(i)–(iii)** ($\theta \in (\frac{1}{2}, 1)$ two-term/single-term/exponential saving + odd-shift dual `FamilyFmdOdd` via real divisor moments $A \ge 1$) and **Corollary 1.4(i)–(v)** (admissible Euler-product density $c_2(\mathbf{h}) > 0$, Rademacher even moments, kurtosis $3 - 2/L$, $2^{-(L-1)}$ antipodal equidistribution, exact $L=1$) (68 theorems) |
| 1026–1091 | `Part24a1`–`Part24b2` (`11` modules) | see `lean/Char2Chowla/AxiomsCheck.lean` | Unconditional `3`-step Frobenius-norm cubic phase annihilation (`lem_3step_cubic_annihilation_l1_multi`), generalized $(k+1)$-step local Walsh ($\alpha = 1$, zero Weil), Multi-Fibre VdC (`prop_multifibre_vdc`), and **complete arbitrary-order ($L \ge 1$), arbitrary-shift ($\mathbf{h}$) Char-2 Chowla over $\mathbb{F}_2[T]$ at explicit exponent $1$** (`thm_complete_char2_chowla_slice`, `_even`, `_odd`, `_full`, `_corr`) (66 headline checks; 165 public theorems) |

**What is *not* yet certified in Lean.** While `Part1`–`Part24b2` (`68` modules, `1,091` headline theorems) unconditionally verify the Stickelberger–Swan--Dalén mod-8 parity law over $\mathbb{Z}[X]$, **`hcos`-free Theorem 1.3(i)–(iii) and Corollary 1.4(i)–(v)** (`Part15d`, `Part23a1`–`Part23c2`), **ALL FOUR Cases~A--D and affine translates** of Theorem 1.1 over $\mathbb{F}_2[T]$ at explicit exponent~$1$ (`Part19a`–`Part21b`), **Theorem 1.2(i) for all $2^d$-point square hypercubes** ($d \ge 1$, all $n \ge 1$) at explicit exponent~$1$ (`Part22a1`–`Part22b3`), AND **the complete arbitrary-order ($L \ge 1$), arbitrary-shift ($\mathbf{h}$) characteristic-$2$ Chowla conjecture over $\mathbb{F}_2[T]$ at explicit exponent~$1$** (`Part24a1`–`Part24b2`, closing Subsections 7.7–7.8 over $\mathbb{F}_2[T]$), the following remain at the prose-manuscript / Python-checked level: general even prime powers $q = 2^r$ ($r \ge 2$), the Chebotarev spectral $L^1$ rate Theorem 1.2(ii), and Subsections 7.1–7.6 (sharp odd-order exponential Chowla, Selberg $O(m^{-2})$ even/odd mixed-shift slices, $2$-step supercritical iterated VdC, and Double-Frobenius Master $\Phi^\infty$).

---

## Repository Layout

```text
fq-char2-full-chowla-collapse/
├── README.md
├── LICENSE
├── CITATION.cff
├── .gitignore
├── paper/
│   ├── main.tex                                 # Full exponent-1 + Section 7 odd-order, Selberg O(m^-2), 2-step VdC & Double-Frobenius Phi^inf manuscript
│   ├── main.pdf                                 # Freshly compiled 67-page PDF (tectonic / pdflatex + bibtex)
│   └── refs.bib                                 # Verified published / archival references
├── lean/
│   ├── lean-toolchain                           # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                            # Lake project (Char2Chowla + AxiomsCheck)
│   ├── Char2Chowla.lean                         # Root library import
│   ├── verify_axioms.py                         # Release gate: compile + #print axioms audit
│   └── Char2Chowla/
│       ├── Part1QuadraticCollapse.lean          # Part 1 (8 headline theorems)
│       ├── Part2DoubleFrobenius.lean            # Part 2 (12 headline theorems)
│       ├── Part3EvenOrders2s.lean               # Part 3 (15 headline theorems)
│       ├── Part4FullSpaceL1.lean                # Part 4 (15 headline theorems)
│       ├── Part5Char2PolyBridge.lean            # Part 5 (polynomial ZMod-2 bridge + audit guards, 23 theorems)
│       ├── Part6StickelbergerDalens.lean        # Part 6 (Stickelberger–Dalén parity bridge, 18 theorems)
│       ├── Part7EndToEndCosetChowla.lean        # Part 7 (end-to-end coset Chowla assembly, 8 theorems)
│       ├── Part8WittHenselMod8.lean             # Part 8 (Witt–Hensel mod-8 & exact differentials, 16 theorems)
│       ├── Part9KernelMomentAndFullSpace.lean   # Part 9 (kernel/divisor moments, hypercube L1, 22 theorems)
│       ├── Part10StickelbergerResultantBridge.lean # Part 10 (companion resultant & Stickelberger bridge, 27 theorems)
│       ├── Part11EulerTraceAndResidueCollapse.lean # Part 11 (Euler trace & Step 3 residue collapse, 44 theorems)
│       ├── Part12DoubleFrobeniusAndCRTPlancherel.lean # Part 12 (Double-Frobenius & CRT Plancherel, 66 theorems)
│       ├── Part13StickelbergerMod8Unconditional.lean  # Part 13 (unconditional mod-8 Stickelberger-Swan-Dalén, 19 theorems)
│       ├── Part14SmoothFactorAndFourRegionAssembly.lean # Part 14 (smooth average, Rankin, 4-region balancing, 6 theorems)
│       ├── Part15aMod8HenselAndInfCancel.lean   # Part 15a (mod-8 Hensel split & infinity-place cancellation, 43 theorems)
│       ├── Part15bFinitePlaceEulerCollapse.lean # Part 15b (pure char-2 derivative finite-place collapse & polar rank, 22 theorems)
│       ├── Part15cEulerFactorBridge.lean        # Part 15c (per-factor Euler bridge & charpoly square law, 2 theorems)
│       ├── Part15dUnconditionalCosetChowla.lean # Part 15d (unconditional hcos-free Thm 1.3(i) + sqrt-kernel bound, 10 theorems)
│       ├── Part16EndToEndFullSpaceChowla.lean   # Part 16 (end-to-end Thm 1.1 & 1.2 full-space assembly, 37 theorems)
│       ├── Part17aPolyStratificationAndCounting.lean # Part 17a (UFD stratification, Regions I/II, Lemma 5.2/5.3, 68 theorems)
│       ├── Part17bDoubleFrobeniusLocalPhase.lean    # Part 17b (pure char-2 resInf CRT, cubic Walsh <= 2/3, 32 theorems)
│       ├── Part17cDoubleFrobeniusGlobalBridge.lean  # Part 17c (general-shift shear, char-2 IBP, phiDF CRT split, 68 theorems)
│       ├── Part17dRegionIIIRegionIVAndFullSpaceUnconditional.lean # Part 17d (Frobenius box, Region III, 2D resChar Fourier, 29 theorems)
│       ├── Part17eRegionIVAndTheorem11Assembly.lean # Part 17e (inductive CRT Walsh product L^1 factorization, 34 theorems)
│       ├── Part17fGlobalPhaseClosure.lean           # Part 17f (phiP=localPhiSimple, finTrace=phiDF, unconditional CRT factorization, 28 theorems)
│       ├── Part17gRegionIVAndTheorem11Final.lean    # Part 17g (Region IV fibre Plancherel, cutoff-R Region III & Region IV bound, 28 theorems)
│       ├── Part17hUnconditionalTheorem11Closure.lean # Part 17h (unconditional full-space even-deg Theorem 1.1 closure, 17 theorems)
│       ├── Part18aFullModulusParsevalOneThird.lean   # Part 18a (full-modulus Parseval upgrade -1/3+eps, 13 theorems)
│       ├── Part18b1OddDegFiveNinths.lean            # Part 18b1 (54-scaled moment reduction & S_20/S_21, 17 theorems)
│       ├── Part18b2OddDegFiveNinthsComplete.lean    # Part 18b2 (parity-free bridge & odd-deg 5/9 bound, 16 theorems)
│       ├── Part18b3EvenDegFiveNinths.lean           # Part 18b3 (real-integer even-deg 5/9 + parity-free merge, 13 theorems)
│       ├── Part18cFourNinthsTheorem.lean            # Part 18c (unconditional full-space -4/9+eps Theorem 1.1, 8 theorems)
│       ├── Part19aW8LocalBound.lean                 # Part 19a (shifted W(8) local bound, 28 theorems)
│       ├── Part19b1FibreVdCProp3.lean               # Part 19b1 (Proposition 3 fibre VdC & divisor moment, 10 theorems)
│       ├── Part19bFibreVdCExponentOne.lean          # Part 19b (unconditional Case A O(n^-1) NO eps Theorem 1.1, 4 theorems)
│       ├── Part20a1OddLocalization.lean             # Part 20a1 (odd-degree Double-Frobenius CRT localization, 7 theorems)
│       ├── Part20a2OddFibreVdC.lean                 # Part 20a2 (odd-degree fibre van der Corput, 6 theorems)
│       ├── Part20bCaseBAndAllDegExpOne.lean         # Part 20b (unconditional Case B & all-degree O(n^-1) NO eps, 8 theorems)
│       ├── Part21a1RestrictedBoxAndCompletion.lean  # Part 21a1 (T-restricted boxes, X-twisted Walsh & W(8), 16 theorems)
│       ├── Part21a2RestrictedVdC.lean               # Part 21a2 (T-restricted even/odd fibre VdC bounds, 5 theorems)
│       ├── Part21a3RestrictedEvenL1.lean            # Part 21a3 (abstract even L1 + Case A & restricted even L1, 9 theorems)
│       ├── Part21a4RestrictedOddL1.lean             # Part 21a4 (restricted odd L1 & Case B all m >= 1 L1, 2 theorems)
│       ├── Part21bCasesCDAndAffineExpOne.lean       # Part 21b (Cases C-D + affine translates + all Cases A-D Thm 1.1, 23 theorems)
│       ├── Part22a1HypercubeLocalChar.lean          # Part 22a1 (d-dim subspace V, 2^d<=q_P, lem:hypercube-char, even/odd box splits, 17 theorems)
│       ├── Part22a2PowerSumsAndPostShear.lean       # Part 22a2 (L_V, power sums, lambda_V, sheared cube, lem:post-shear <= 2^{d+1}q_P, 14 theorems)
│       ├── Part22a3ShiftedHypercubeWd.lean          # Part 22a3 (lem:Wd parts a/b/c + localWalsh <= 2^{d+2}q_P, 5 theorems)
│       ├── Part22b1HypercubeFibreVdC.lean           # Part 22b1 (constants A_d, C_d, gamma_d, general-K divisor moment, prop:vdc-hyper, 10 theorems)
│       ├── Part22b2HypercubeEvenAssembly.lean       # Part 22b2 (d-cutoffs, trichotomy, even-degree hypercube L^1 exp-1 assembly, 3 theorems)
│       ├── Part22b3HypercubeOddAndTheorem12.lean    # Part 22b3 (odd L^1 + unified Thm 1.2(i) all d>=1, n>=1 + d=2 4-pt corollary, 6 theorems)
│       ├── Part23a1EvenOrder2sCosetCollapse.lean    # Part 23a1 (2s-point collapse, mod-8 inf cancel, M_1=sqfree, Dickson slices, 11 theorems)
│       ├── Part23a2PartialFractionAndKernelMoment.lean # Part 23a2 (char-2 <=2s-2 roots, CRT PF fibre count, Lem 3.1 kernel moment, 10 theorems)
│       ├── Part23a3RealDivisorMoment.lean           # Part 23a3 (real A>=1 divisor moment Lem 3.2 via ODE & Euler congruence, 8 theorems)
│       ├── Part23b1GoodFibreAndMasterTwoTerm.lean   # Part 23b1 (IsEvenCosetInvariant, Q(0)-weighted master two-term engine, 11 theorems)
│       ├── Part23b2Theorem13EvenBranch.lean         # Part 23b2 (Thm 1.3(i)-(ii): density 2^{1-K}, two/single-term, exp saving, 5 theorems)
│       ├── Part23b3Theorem13OddShiftDual.lean       # Part 23b3 (Thm 1.3(iii): FamilyFmdOdd, IsOddCosetInvariant, X-duality, 7 theorems)
│       ├── Part23c1AdmissibleEulerDensity.lean      # Part 23c1 (Cor 1.4(i): c_2(h)>0 Euler product & admissible density, 8 theorems)
│       ├── Part23c2RademacherAndAntipodal.lean      # Part 23c2 (Cor 1.4(ii)-(v): even moments, kurtosis, 2^{-(L-1)} antipodal, L=1 exact, 8 theorems)
│       ├── Part24a1CubicAnnihilation.lean           # Part 24a1 (Y_FN(B), 3-step cubic annihilation, global L^1 pole-avoidance, 9 checks)
│       ├── Part24a2GenKPlusOneWalsh.lean            # Part 24a2 (S^{(k)} symmetric difference, stabilizer bound, gen (k+1)-step Walsh, 7 checks)
│       ├── Part24b1ACauchySchwarzAndCongr.lean      # Part 24b1A (iteratedSubgroupCS, FN congruence count, CRT Fourier completion, 7 checks)
│       ├── Part24b1MultiFibreVdC.lean               # Part 24b1 (Multi-Fibre FN Van der Corput prop_multifibre_vdc, 4 checks)
│       ├── Part24b2ABinPackAndRankin.lean           # Part 24b2A (greedyBinPack <= 2s bins, Rankin j_0-smooth & squarefull tails, 5 checks)
│       ├── Part24b2B1SelbergCore.lean               # Part 24b2B1 (two-linear-form polynomial Selberg upper sieve, 5 checks)
│       ├── Part24b2B2Regime2Density.lean            # Part 24b2B2 (Euler factor square bound & Regime 2 pairwise density, 3 checks)
│       ├── Part24b2CFibreFactorization.lean         # Part 24b2C (arbitrary-shift fibre grouping & multi-fibre CRT split, 6 checks)
│       ├── Part24b2CRegimeBounds.lean               # Part 24b2CR (windowed divisor lemma, 1- & 2-prime bounds, large-m params, 6 checks)
│       ├── Part24b2CSplitAndRegimes.lean            # Part 24b2CS (AdmissibleSplit VdC bridge & Regime 0/1/2/4B-i bounds, 5 checks)
│       ├── Part24b2CompleteChar2Chowla.lean         # Part 24b2 (Thm 1.4 slice/even/odd/full L^1 & complete all-h corr at exp 1, 9 checks)
│       └── AxiomsCheck.lean                         # #print axioms audit on all 1,091 headline theorems
└── python/
    ├── run_all_fast.py                          # Fast verification runner (13 suites, EXIT=0)
    ├── verify_arbitrary_shift_chowla.py         # Subsections 7.7-7.8 3-step FN cubic annihilation & Multi-Fibre VdC verifier (282,181 checks)
    ├── verify_exact_walsh_and_full_parseval.py  # Exact 5/9 Walsh mean, c_d, full-modulus Parseval, & W(8)/Thm 14 verifier (86 checks)
    ├── verify_exponent_one_and_hypercubes.py    # Exponent-1 Cases A-D & elementary hypercube W_d / Pi_d verifier (455 checks)
    ├── verify_odd_shifts_caseCD.py              # Theorem 1.1 Cases C & D (h = T, T^3) verifier
    ├── verify_odd_order_and_mixed_slices.py     # Sharp odd-order ell_q(k), odd-shift dual & even/odd Selberg O(m^-2) verifier (16,279 checks)
    ├── verify_supercritical_and_doublefrob.py   # 2-step supercritical VdC & Double-Frobenius Phi^inf / 59.45% L>=1 Chowla verifier (36,020 checks)
    ├── verify_fruit1_r2_fixes.py                # R2 audit-fix re-verification + LaTeX integrity
    ├── wave78a_char2_collapse_probe.py          # Quadratic collapse, threshold & Dickson probe
    ├── wave78b_char2_rank_probe.py              # Exhaustive rank landscape & Goldbach slice census
    ├── wave80_char2_full_m2m_probe.py           # Double-Frobenius localization & 2D Walsh probe
    ├── wave81a_char2_2s_chowla_probe.py         # Even-order 2s-point collapse & Rademacher probe
    ├── wave82a_full_char2_chowla_probe.py       # Full-space L1-Plancherel & 4-point dichotomy probe
    └── wave82b_full_chowla_audit_4pt_probe.py   # Exhaustive E[g_P] census, odd-deg sweeps & DP audit
```

---

## Standalone Reproduction Instructions

```bash
# 1. Fast pure-stdlib Python verification suite (Python 3.10+, isolated mode, < 60s)
python -B -I python/run_all_fast.py

# 2. Individual verifiers
python -B -I python/verify_exact_walsh_and_full_parseval.py
python -B -I python/verify_exponent_one_and_hypercubes.py
python -B -I python/verify_odd_shifts_caseCD.py
python -B -I python/verify_fruit1_r2_fixes.py

# 3. Lean 4.36.0 build and headline-theorem axioms audit (requires elan / Lean v4.36.0)
cd lean && lake build

# 4. Lean release gate against an already-built Mathlib Lake project
python -B -I lean/verify_axioms.py --mathlib-project <path-to-built-lake-project>

# Or check individual modules against an existing Mathlib cache:
# lake env lean Char2Chowla/Part1QuadraticCollapse.lean
# lake env lean Char2Chowla/Part2DoubleFrobenius.lean
# lake env lean Char2Chowla/Part3EvenOrders2s.lean
# lake env lean Char2Chowla/Part4FullSpaceL1.lean
# lake env lean Char2Chowla/Part5Char2PolyBridge.lean
# lake env lean Char2Chowla/Part6StickelbergerDalens.lean
# lake env lean Char2Chowla/Part7EndToEndCosetChowla.lean
# lake env lean Char2Chowla/Part8WittHenselMod8.lean
# lake env lean Char2Chowla/AxiomsCheck.lean

# 5. Compile LaTeX manuscript
cd paper && pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```

## Contact

- **Author:** HY Wang (Northeast Agricultural University, NEAU)
- **Email:** `mianyuanchaofanhenhaochi@neau.edu.cn`

## License

MIT License. See `LICENSE`.

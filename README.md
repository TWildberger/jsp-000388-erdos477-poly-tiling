# Erdős Problem #477 (`JSP-000388`): Polynomial Value-Set Tiling Complements of `ℤ` — Lean 4.36.0 Formalization

**Authors:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`) & Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem; ORCID: `0009-0007-0497-5998`)

Standalone, clean-room, zero-`sorry`, zero-`native_decide` **Lean `v4.36.0`** (stock Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Palomar `v0.4`) formalization for **Erdős Problem #477** (`JSP-000388`, *Polynomial Value-Set Tiling Complements of `ℤ`* — Erdős & Graham 1980, p. 95; Sekanina 1959; AlphaProof, Adenwalla, and Bloom 2026).

---

## 1. Main Machine-Checked Theorems (`Solution.lean`)

All theorem declarations inside `namespace Erdos477` (`open Polynomial Set`) match `Challenge.lean` and `FormalConjectures/ErdosProblems/477.lean` verbatim, augmented by the complete degree-`2` impossibility theorem:

| Theorem in `Solution.lean` | Mathematical Result | Status & Axiom Footprint |
| :--- | :--- | :--- |
| `Erdos477.erdos_477` | **Affirmative Resolution of Erdős Problem #477:** $\exists f \in \mathbb{Z}[X]$ with $\deg f \ge 2$ and $\exists A \subseteq \mathbb{Z}$ such that every $z \in \mathbb{Z}$ has a unique representation $z = a + f(x)$ ($a \in A$, $f(x) \in \mathrm{range}(f.\mathrm{eval})$), witnessed by $f(X) = X^{50}$. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |
| `Erdos477.erdos_477.variants.monomial` | **Even-Monomial Tiling Existence (`FormalConjectures`):** Refutes the claim that every monomial $X^k$ ($k \ge 2$) admits no unique additive tiling complement $A \subseteq \mathbb{Z}$ (via $k = 50$). | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |
| `Erdos477.erdos_477.variants.S_sq` | **Square Value-Set Obstruction (Sekanina 1959):** $f(X) = X^2$ admits no unique additive tiling complement $A \subseteq \mathbb{Z}$. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |
| `Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero` | **Quadratic Divisibility Obstruction (`FormalConjectures`):** $f(X) = a X^2 + b X + c$ ($a \ne 0$, $b \ne 0$, $a \mid b$) admits no unique additive tiling complement $A \subseteq \mathbb{Z}$. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |
| `Erdos477.degree_two_no_complement` | **Complete Degree-2 Obstruction (AlphaProof & Adenwalla):** *No* polynomial $f \in \mathbb{Z}[X]$ with $\deg f = 2$ admits a unique additive tiling complement $A \subseteq \mathbb{Z}$. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |

---

## 2. Clean-Room Mathematical Architecture

1. **Complete Degree-2 Obstruction (`Erdos477Proofs/DegreeTwoObstruction.lean`):**
   - For $f(X) = c_2 X^2 + c_1 X + c_0 \in \mathbb{Z}[X]$ with $c_2 \ne 0$, uniform quadratic semi-boundedness ($c_2 x^2 + c_1 x + c_0 \ge c_0 - c_1^2$ when $c_2 > 0$, and $\le c_0 + c_1^2$ when $c_2 < 0$) forces any covering complement $A \subseteq \mathbb{Z}$ to be infinite (`infinite_of_quadratic_cover`).
   - By pigeonhole modulo $|2 c_1|$ (when $c_1 \ne 0$) or modulo $|4 c_2|$ (when $c_1 = 0$), $A$ contains distinct elements $a_1 \ne a_2$ with $a_1 - a_2 = 2 c_1 k$ or $a_1 - a_2 = 4 c_2 k$ ($k \ge 1$). The identities $f(k) - f(-k) = 2 c_1 k$ (for $c_1 \ne 0$) and $f(k + 1) - f(k - 1) = 4 c_2 k$ (for $c_1 = 0$) yield colliding representations $a_1 + f(-k) = a_2 + f(k)$ or $a_1 + f(k - 1) = a_2 + f(k + 1)$, contradicting uniqueness.

2. **Transfinite / Countable Greedy Tiling Engine (`Erdos477Proofs/GreedyTiling.lean`):**
   - Formalizes T. F. Bloom's greedy difference-avoidance criterion `HasGreedyAvoidance B`: if $0 \in B$ and every finite subset $C \subseteq \mathbb{Z} \setminus B$ admits $b \in B$ such that $(b - C) \cap (B - B) = \emptyset$, then choosing $a_n = z_n - b_n$ along the `Denumerable.ofEncodable` enumeration of $\mathbb{Z}$ produces $A = \bigcup_{n \in \mathbb{N}} A_n$ satisfying $\mathbb{Z} = A \oplus B$ (`exists_unique_complement_of_hasGreedyAvoidance`).

3. **Divided Differences & Vandermonde Row-Operation Factorization (`Erdos477Proofs/DividedDifferences.lean`):**
   - Constructs the Newton divided-difference table `divDiff`, proves exact polynomial interpolation at distinct nodes (`newtonInterpPoly_eval`), establishes the Cauchy–Rolle intermediate-point derivative formula $f[t_0, \dots, t_m] = f^{(m)}(\xi) / m!$ (`exists_divDiffSlice_eq_deriv_div_factorial`), and proves the exact $n \times n$ Vandermonde determinant factorization $\det [g_j(t_i)] = \bigl(\prod_{i < k} (t_k - t_i)\bigr) \cdot \det [g_j[t_0, \dots, t_i]]$ (`det_eval_eq_prod_diff_mul_det_divDiff`).

4. **Fermat-Curve $3 \times 3$ and $6 \times 6$ Wronskian Determinant Exclusion (`Erdos477Proofs/FermatCurveWronskian.lean`):**
   - To prove sparse difference avoidance for $B_{50} = \{n^{50} : n \in \mathbb{N}\}$ over stock Mathlib without algebraic geometry or Salberger's global determinant method on surfaces, we pass to rational approximations $(t_i, s_i) = (u_i / x_i, v_i / x_i)$ of the Fermat curve $t^d + s(t)^d = 1$, $s(t) = (1 - t^d)^{1/d}$ ($d = 50$).
   - Proves the exact closed-form $6 \times 6$ Wronskian identity for the quadratic basis $(1, t, t^2, s(t), t s(t), s(t)^2)$:
     $$W(t) = 4 (d - 1)^4 (d - 2)(d + 1)(2d - 1)\, s(t)^4 (1 - t^d)^{-11} t^{4d - 11} (1 + t^d)(1 - 2 t^d)(2 - t^d),$$
     whose *only* interior vanishing locus on $(0, 1)$ is the inflection point $t^d = 1/2$ (`det_fermatBasisDeriv_eq_wronskian`).
   - Combines the $6 \times 6$ integer quadratic monomial determinant $D_6$ (`no_six_points_in_d6_box`) away from $t = 0$ and $1 - 2 t^{50} = 0$ with the $3 \times 3$ integer linear determinant $D_3$ (`no_three_points_in_d3_box`, driven by strict concavity $s''(t) < 0$) across both collars.

5. **Archimedean Localization & Three-Regime Bin Counting (`Erdos477Proofs/EvenPowerAvoidance.lean`):**
   - For $m \in [R^{490}, 2 R^{490}]$ and $c \notin B_{50}$, every solution $x^{50} - y^{50} = m^{50} - c$ satisfies $m < x$, $R^{480} \le y < x \le 9 R^{500}$, Fermat-curve proximity $|s_i - s(t_i)| \le 2^{49} R^{-24499}$, and coordinate separation $\ge (81 R^{1000})^{-1}$.
   - Partitioning each symmetric branch $(u/x)^{50} \le 3/4$ into Collar 1 ($t \le 1/R$, $\le 2(R^{487}+1)$ points via $D_3$), Collar 2 ($|1 - 2 t^{50}| \le 1/R$, $\le 2(2^{74} R^{489}+1)$ points via $D_3$ and $x \le 4 R^{490}$), and the Main Bulk ($\le 5(R^{409}+1)$ points via $D_6$) bounds bad candidates per $c \in C$ by $O(R^{489}) \ll R^{490} + 1$, proving `hasGreedyAvoidance_pow50Set`, `Erdos477.erdos_477`, and `Erdos477.erdos_477.variants.monomial`.

---

## 3. Build & Independent Kernel Verification

```bash
LEAN_NUM_THREADS=2 lake build Challenge Solution Audit
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

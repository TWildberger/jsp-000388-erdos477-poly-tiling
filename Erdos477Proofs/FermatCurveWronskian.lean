/-
Copyright 2026 The Formal Conjectures Authors, Tyler Wildberger, and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.Derivative
public import Erdos477Proofs.DividedDifferences
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Fermat Curve Wronskian and Homogeneous `3 × 3` / `6 × 6` Box Exclusion Lemmas

Establishes the exact closed-form `6 × 6` quadratic-monomial Wronskian on the Fermat curve
`s(t) = (1 - t^d)^{1/d}` (`d ≥ 6`):
`W(1, t, t², s, t s, s²)(t) = 4 (d - 1)⁴ (d - 2)(d + 1)(2d - 1) s(t)⁴ (1 - t^d)^{-11} t^{4d - 11} (1 + t^d)(1 - 2 t^d)(2 - t^d)`
together with the two integer determinant exclusion theorems `no_three_points_in_d3_box` (`D₃`)
and `no_six_points_in_d6_box` (`D₆`).
-/

@[expose] public section

open Polynomial Matrix

namespace Erdos477Proofs

/-- The real Fermat curve branch `s(t) = (1 - t^d)^{1/d}`. -/
public noncomputable def fermatS (d : ℕ) (t : ℝ) : ℝ :=
  (1 - t ^ d) ^ ((1 : ℝ) / (d : ℝ))

public lemma fermatS_nonneg (d : ℕ) {t : ℝ} (ht : t ^ d ≤ 1) : 0 ≤ fermatS d t :=
  Real.rpow_nonneg (by linarith) _

public lemma fermatS_le_one (d : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ^ d ≤ 1) :
    fermatS d t ≤ 1 := by
  unfold fermatS
  have hpow : 0 ≤ t ^ d := pow_nonneg ht0 d
  exact Real.rpow_le_one (by linarith) (by linarith) (by positivity)

public lemma fermatS_pow_d {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ^ d ≤ 1) :
    (fermatS d t) ^ d = 1 - t ^ d := by
  unfold fermatS
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [one_div_mul_cancel hd0, Real.rpow_one]

/-- Natural-power lower bound: if `3 ≤ d`, `0 ≤ y`, and `1 / 8 ≤ y ^ d`, then `1 / 2 ≤ y`. -/
private lemma half_le_of_eighth_le_pow {d : ℕ} (hd : 3 ≤ d) {y : ℝ} (hy : 0 ≤ y)
    (hpow : (1 : ℝ) / 8 ≤ y ^ d) : (1 : ℝ) / 2 ≤ y := by
  by_contra! hlt
  have h1 : y ^ d < ((1 : ℝ) / 2) ^ d := pow_lt_pow_left₀ hlt hy (by omega)
  have h2 : ((1 : ℝ) / 2) ^ d ≤ ((1 : ℝ) / 2) ^ 3 := by
    have : ((1 : ℝ) / 2) ^ d = ((1 : ℝ) / 2) ^ 3 * ((1 : ℝ) / 2) ^ (d - 3) := by
      rw [← pow_add, show 3 + (d - 3) = d by omega]
    rw [this]
    exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  norm_num at h2
  linarith

/-- Mean-value-free `d`-th root stability bound: if `3 ≤ d`, `0 ≤ t`, `t ^ d ≤ 3 / 4`, `0 ≤ s`,
and `|s ^ d - (1 - t ^ d)| ≤ err ≤ 1 / 8`, then `|s - fermatS d t| ≤ 2^(d - 1) * err`. -/
public lemma abs_sub_fermatS_le {d : ℕ} (hd : 3 ≤ d) {t s err : ℝ}
    (_ht0 : 0 ≤ t) (htd : t ^ d ≤ 3 / 4) (hs0 : 0 ≤ s)
    (herr : |s ^ d - (1 - t ^ d)| ≤ err) (herr_hi : err ≤ 1 / 8) :
    |s - fermatS d t| ≤ (2 : ℝ) ^ (d - 1) * err := by
  have hf_pow : (fermatS d t) ^ d = 1 - t ^ d := fermatS_pow_d (by omega) (by linarith)
  have hf_half : (1 : ℝ) / 2 ≤ fermatS d t :=
    half_le_of_eighth_le_pow hd (fermatS_nonneg d (by linarith)) (by linarith)
  have hs_pow_lo : (1 : ℝ) / 8 ≤ s ^ d := by
    linarith [abs_le.mp herr]
  have hs_half : (1 : ℝ) / 2 ≤ s := half_le_of_eighth_le_pow hd hs0 hs_pow_lo
  have hfac : s ^ d - (fermatS d t) ^ d =
      (s - fermatS d t) * ∑ j ∈ Finset.range d, s ^ j * (fermatS d t) ^ (d - 1 - j) := by
    rw [← geom_sum₂_mul s (fermatS d t) d, mul_comm]
  have hsum_lo : ((1 : ℝ) / 2) ^ (d - 1) ≤
      ∑ j ∈ Finset.range d, s ^ j * (fermatS d t) ^ (d - 1 - j) := by
    have h0_mem : (0 : ℕ) ∈ Finset.range d := Finset.mem_range.mpr (by omega)
    have hnonneg : ∀ j ∈ Finset.range d, 0 ≤ s ^ j * (fermatS d t) ^ (d - 1 - j) := by
      intro j _
      exact mul_nonneg (pow_nonneg hs0 j) (pow_nonneg (by linarith) _)
    calc ((1 : ℝ) / 2) ^ (d - 1)
        ≤ s ^ 0 * (fermatS d t) ^ (d - 1 - 0) := by
          simp only [pow_zero, one_mul, Nat.sub_zero]
          exact pow_le_pow_left₀ (by norm_num) hf_half (d - 1)
      _ ≤ ∑ j ∈ Finset.range d, s ^ j * (fermatS d t) ^ (d - 1 - j) :=
          Finset.single_le_sum hnonneg h0_mem
  have hsum_pos : 0 < ∑ j ∈ Finset.range d, s ^ j * (fermatS d t) ^ (d - 1 - j) :=
    lt_of_lt_of_le (by positivity) hsum_lo
  have habs_eq : |s ^ d - (1 - t ^ d)| =
      |s - fermatS d t| * ∑ j ∈ Finset.range d, s ^ j * (fermatS d t) ^ (d - 1 - j) := by
    rw [← hf_pow, hfac, abs_mul, abs_of_pos hsum_pos]
  have hmul_le : |s - fermatS d t| * ((1 : ℝ) / 2) ^ (d - 1) ≤ err := by
    calc |s - fermatS d t| * ((1 : ℝ) / 2) ^ (d - 1)
        ≤ |s - fermatS d t| * ∑ j ∈ Finset.range d, s ^ j * (fermatS d t) ^ (d - 1 - j) :=
          mul_le_mul_of_nonneg_left hsum_lo (abs_nonneg _)
      _ = |s ^ d - (1 - t ^ d)| := habs_eq.symm
      _ ≤ err := herr
  have hinv : (2 : ℝ) ^ (d - 1) * ((1 : ℝ) / 2) ^ (d - 1) = 1 := by
    rw [← mul_pow]; norm_num
  calc |s - fermatS d t|
      = |s - fermatS d t| * (((1 : ℝ) / 2) ^ (d - 1) * (2 : ℝ) ^ (d - 1)) := by
        rw [mul_comm (((1 : ℝ) / 2) ^ (d - 1)), hinv, mul_one]
    _ = (2 : ℝ) ^ (d - 1) * (|s - fermatS d t| * ((1 : ℝ) / 2) ^ (d - 1)) := by ring
    _ ≤ (2 : ℝ) ^ (d - 1) * err :=
        mul_le_mul_of_nonneg_left hmul_le (by positivity)

/-! ### General `n × n` Matrix Determinant Perturbation Lemma -/

private lemma finset_prod_nonneg_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (hle : ∀ i ∈ s, a i ≤ b i) :
    (∏ i ∈ s, a i) ≤ ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      have ha0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x s)
      have hb0 : 0 ≤ b x := le_trans ha0 (hle x (Finset.mem_insert_self x s))
      have hs0 : 0 ≤ ∏ i ∈ s, a i :=
        Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul (hle x (Finset.mem_insert_self x s))
        (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
            (fun i hi => hle i (Finset.mem_insert_of_mem hi))) hs0 hb0

private lemma finset_prod_abs_le_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, |f i| ≤ B) :
    |∏ i ∈ s, f i| ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, abs_mul, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))) (abs_nonneg _) hB

private lemma abs_prod_sub_prod_le :
    ∀ (m : ℕ) (a b : ℕ → ℝ) (M ε : ℝ), 1 ≤ M → 0 ≤ ε →
      (∀ i < m, |a i| ≤ M) → (∀ i < m, |b i| ≤ M) → (∀ i < m, |a i - b i| ≤ ε) →
      |(∏ i ∈ Finset.range m, a i) - (∏ i ∈ Finset.range m, b i)| ≤
        (m : ℝ) * M ^ (m - 1) * ε := by
  intro m
  induction m with
  | zero =>
      intro a b M ε _ _ _ _ _
      simp
  | succ m ih =>
      intro a b M ε hM hε ha hb hab
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      rcases m with _ | m'
      · simp only [Finset.range_zero, Finset.prod_empty, one_mul, Nat.sub_self, pow_zero]
        have h0 := hab 0 (by omega)
        push_cast; linarith
      · let Pa : ℝ := ∏ i ∈ Finset.range (m' + 1), a i
        let Pb : ℝ := ∏ i ∈ Finset.range (m' + 1), b i
        have hsplit : Pa * a (m' + 1) - Pb * b (m' + 1) =
            (Pa - Pb) * a (m' + 1) + Pb * (a (m' + 1) - b (m' + 1)) := by ring
        have hM0 : 0 ≤ M := by linarith
        have hPb_le : |Pb| ≤ M ^ (m' + 1) := by
          have h := finset_prod_abs_le_pow (Finset.range (m' + 1)) b hM0
            (fun i hi => hb i (lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self _)))
          simpa [Pb] using h
        have hih := ih a b M ε hM hε
          (fun i hi => ha i (by omega))
          (fun i hi => hb i (by omega))
          (fun i hi => hab i (by omega))
        simp only [Nat.add_sub_cancel] at hih
        have ham : |a (m' + 1)| ≤ M := ha (m' + 1) (Nat.lt_succ_self _)
        have habm : |a (m' + 1) - b (m' + 1)| ≤ ε := hab (m' + 1) (Nat.lt_succ_self _)
        have h1 : |Pa - Pb| * |a (m' + 1)| ≤ (((m' + 1 : ℕ) : ℝ) * M ^ m' * ε) * M :=
          mul_le_mul hih ham (abs_nonneg _) (by positivity)
        have h2 : |Pb| * |a (m' + 1) - b (m' + 1)| ≤ M ^ (m' + 1) * ε :=
          mul_le_mul hPb_le habm (abs_nonneg _) (by positivity)
        calc |Pa * a (m' + 1) - Pb * b (m' + 1)|
            = |(Pa - Pb) * a (m' + 1) + Pb * (a (m' + 1) - b (m' + 1))| := by rw [hsplit]
          _ ≤ |(Pa - Pb) * a (m' + 1)| + |Pb * (a (m' + 1) - b (m' + 1))| := abs_add_le _ _
          _ = |Pa - Pb| * |a (m' + 1)| + |Pb| * |a (m' + 1) - b (m' + 1)| := by
              rw [abs_mul, abs_mul]
          _ ≤ (((m' + 1 : ℕ) : ℝ) * M ^ m' * ε) * M + M ^ (m' + 1) * ε := add_le_add h1 h2
          _ = ((m' + 1 + 1 : ℕ) : ℝ) * M ^ (m' + 1 + 1 - 1) * ε := by
              simp only [Nat.add_sub_cancel]
              push_cast
              rw [pow_succ]
              ring

/-- General `n × n` determinant Lipschitz bound: if `|A i k| ≤ M`, `|B i k| ≤ M` (`M ≥ 1`), and
`|A i k - B i k| ≤ ε` (`ε ≥ 0`), then `|A.det - B.det| ≤ n! * n * M^(n - 1) * ε`. -/
public lemma abs_det_sub_det_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {M ε : ℝ}
    (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hA : ∀ i k, |A i k| ≤ M) (hB : ∀ i k, |B i k| ≤ M)
    (hAB : ∀ i k, |A i k - B i k| ≤ ε) :
    |A.det - B.det| ≤ (n.factorial : ℝ) * (n : ℝ) * M ^ (n - 1) * ε := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  calc |∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i -
         Equiv.Perm.sign σ • ∏ i : Fin n, B (σ i) i)|
      ≤ ∑ σ : Equiv.Perm (Fin n),
        |Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i -
         Equiv.Perm.sign σ • ∏ i : Fin n, B (σ i) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (n : ℝ) * M ^ (n - 1) * ε := by
        refine Finset.sum_le_sum ?_
        intro σ _
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        have hsmul :
            Equiv.Perm.sign σ • (∏ i : Fin n, A (σ i) i) -
              Equiv.Perm.sign σ • (∏ i : Fin n, B (σ i) i) =
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ((∏ i : Fin n, A (σ i) i) - (∏ i : Fin n, B (σ i) i)) := by
          simp [Units.smul_def, zsmul_eq_mul, mul_sub]
        rw [hsmul, abs_mul, hsign, one_mul]
        let a' : ℕ → ℝ := fun i => if h : i < n then A (σ ⟨i, h⟩) ⟨i, h⟩ else 1
        let b' : ℕ → ℝ := fun i => if h : i < n then B (σ ⟨i, h⟩) ⟨i, h⟩ else 1
        have hpa : (∏ i : Fin n, A (σ i) i) = ∏ i ∈ Finset.range n, a' i := by
          rw [← Fin.prod_univ_eq_prod_range]
          refine Finset.prod_congr rfl ?_
          intro i _; simp [a', i.2]
        have hpb : (∏ i : Fin n, B (σ i) i) = ∏ i ∈ Finset.range n, b' i := by
          rw [← Fin.prod_univ_eq_prod_range]
          refine Finset.prod_congr rfl ?_
          intro i _; simp [b', i.2]
        rw [hpa, hpb]
        exact abs_prod_sub_prod_le n a' b' M ε hM hε
          (fun i hi => by simp [a', hi, hA])
          (fun i hi => by simp [b', hi, hB])
          (fun i hi => by simp [a', b', hi, hAB])
    _ = (n.factorial : ℝ) * (n : ℝ) * M ^ (n - 1) * ε := by
        simp [Fintype.card_perm, Fintype.card_fin]
        ring

/-- Upper bound `|A.det| ≤ n! * B^n` when all entries satisfy `|A i k| ≤ B` (`0 ≤ B`). -/
public lemma abs_det_le_factorial_mul_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hA : ∀ i k, |A i k| ≤ B) :
    |A.det| ≤ (n.factorial : ℝ) * B ^ n := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := by
        refine Finset.sum_le_sum ?_
        intro σ _
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        have hsmul : Equiv.Perm.sign σ • (∏ i : Fin n, A (σ i) i) =
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i : Fin n, A (σ i) i) := by
          simp [Units.smul_def, zsmul_eq_mul]
        rw [hsmul, abs_mul, hsign, one_mul]
        have h := finset_prod_abs_le_pow Finset.univ (fun i : Fin n => A (σ i) i) hB
          (fun i _ => hA (σ i) i)
        simpa [Fintype.card_fin] using h
    _ = (n.factorial : ℝ) * B ^ n := by
        simp [Fintype.card_perm, Fintype.card_fin]

private lemma int_cast_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    ((M.det : ℤ) : ℝ) = (M.map (fun z : ℤ => (z : ℝ))).det := by
  rw [Matrix.det_apply, Matrix.det_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simp [h, Int.cast_prod]

/-! ### Explicit Derivative Chain for `fermatS d` (`j = 0, …, 6`) and Wronskian Formula -/

/-- Auxiliary polynomial `P_k(w)` in `w = t^d` governing `s^{(k+2)}(t)` (`k ≥ 0`):
`s^{(k+2)}(t) = -(d - 1) t^{d - (k + 2)} (1 - t^d)^{1/d - (k + 2)} P_k(t^d)`. -/
public noncomputable def fermatP (d : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 =>
      (C (d - ((k : ℝ) + 2)) + C (((k : ℝ) + 1) * (d + 1)) * X) * fermatP d k +
        C d * X * (1 - X) * Polynomial.derivative (fermatP d k)

/-- Exact polynomial ring identity underlying the `6 × 6` Fermat Wronskian. -/
public lemma fermatP_wronskian_identity (d w : ℝ) :
    40 * ((fermatP d 1).eval w) ^ 3 -
      45 * (fermatP d 1).eval w * (fermatP d 2).eval w +
      9 * (fermatP d 3).eval w =
    (d - 2) * (d + 1) * (2 * d - 1) * (1 + w) * (1 - 2 * w) * (2 - w) := by
  dsimp [fermatP]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_one, Polynomial.derivative_zero, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero]
  ring

/-- Explicit `j`-th derivative (`0 ≤ j ≤ 6`, for `6 ≤ d`) of `fermatS d`. -/
public noncomputable def fermatSDeriv (d : ℕ) : ℕ → ℝ → ℝ
  | 0, t => fermatS d t
  | 1, t => -(t ^ (d - 1)) * (1 - t ^ d) ^ ((1 : ℝ) / (d : ℝ) - 1)
  | k + 2, t =>
      -(((d : ℝ) - 1)) * t ^ (d - (k + 2)) *
        (1 - t ^ d) ^ ((1 : ℝ) / (d : ℝ) - ((k : ℝ) + 2)) *
        (fermatP (d : ℝ) k).eval (t ^ d)

private lemma hasDerivAt_one_sub_pow (d : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - y ^ d) (-((d : ℝ) * t ^ (d - 1))) t := by
  have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow d t)
  exact h.congr_deriv (by ring)

private lemma rpow_split_one_more {u p : ℝ} (hu : u ≠ 0) :
    u ^ p = u ^ (p - 1) * u := by
  rw [Real.rpow_sub_one hu p, div_mul_cancel₀ _ hu]

private lemma hasDerivAt_fermatSDeriv {d : ℕ} (hd : 6 ≤ d) :
    ∀ j < 6, ∀ t : ℝ, 0 < 1 - t ^ d →
      HasDerivAt (fermatSDeriv d j) (fermatSDeriv d (j + 1) t) t := by
  intro j hj t hpos
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne : 1 - t ^ d ≠ 0 := ne_of_gt hpos
  rcases j with _ | _ | k
  · -- j = 0 → 1
    have h1 := (hasDerivAt_one_sub_pow d t).rpow_const (p := (1 : ℝ) / (d : ℝ)) (Or.inl hne)
    have hfun : fermatSDeriv d 0 = fun y : ℝ => (1 - y ^ d) ^ ((1 : ℝ) / (d : ℝ)) := rfl
    rw [hfun]
    refine h1.congr_deriv ?_
    dsimp [fermatSDeriv]
    field_simp [hd0]
  · -- j = 1 → 2
    have hfun : fermatSDeriv d 1 =
        fun y : ℝ => (-1 : ℝ) * y ^ (d - 1) * (1 - y ^ d) ^ ((1 : ℝ) / (d : ℝ) - 1) := by
      ext y; dsimp [fermatSDeriv]; ring
    rw [hfun]
    have h_u := (hasDerivAt_one_sub_pow d t).rpow_const
      (p := (1 : ℝ) / (d : ℝ) - 1) (Or.inl hne)
    have h_t := (hasDerivAt_pow (d - 1) t).const_mul (-1 : ℝ)
    refine (h_t.mul h_u).congr_deriv ?_
    have hrpow : (1 - t ^ d) ^ ((1 : ℝ) / (d : ℝ) - 1) =
        (1 - t ^ d) ^ ((1 : ℝ) / (d : ℝ) - 2) * (1 - t ^ d) := by
      have hsp := rpow_split_one_more (p := (1 : ℝ) / (d : ℝ) - 1) hne
      have hexp : (1 : ℝ) / (d : ℝ) - 1 - 1 = (1 : ℝ) / (d : ℝ) - 2 := by ring
      rwa [hexp] at hsp
    have hexp1 : ((1 : ℝ) / (d : ℝ) - 1 - 1) = (1 : ℝ) / (d : ℝ) - 2 := by ring
    have ht1 : t ^ (d - 1 - 1) = t ^ (d - 2) := by congr 1
    have ht2 : t ^ (d - 1) * t ^ (d - 1) = t ^ (d - 2) * t ^ d := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    dsimp only [fermatSDeriv, fermatP]
    simp only [Polynomial.eval_one, mul_one, Nat.cast_zero, zero_add]
    rw [hexp1, hrpow, ht1, hcast]
    calc (-1 : ℝ) * (((d : ℝ) - 1) * t ^ (d - 2)) *
            ((1 - t ^ d) ^ ((1 : ℝ) / (d : ℝ) - 2) * (1 - t ^ d)) +
          (-1 : ℝ) * t ^ (d - 1) *
            (-((d : ℝ) * t ^ (d - 1)) * ((1 : ℝ) / (d : ℝ) - 1) *
              (1 - t ^ d) ^ ((1 : ℝ) / (d : ℝ) - 2))
        = (-(((d : ℝ) - 1) * t ^ (d - 2))) *
            ((1 - t ^ d) ^ ((1 : ℝ) / (d : ℝ) - 2) * (1 - t ^ d)) +
          (t ^ (d - 1) * t ^ (d - 1)) * (d : ℝ) * ((1 : ℝ) / (d : ℝ) - 1) *
            (1 - t ^ d) ^ ((1 : ℝ) / (d : ℝ) - 2) := by ring
      _ = -(((d : ℝ) - 1)) * t ^ (d - 2) * (1 - t ^ d) ^ ((1 : ℝ) / (d : ℝ) - 2) := by
          rw [ht2]; field_simp [hd0]; ring
  · -- j = k + 2 → k + 3 (with k < 4 and d ≥ 6, so k + 3 ≤ d)
    have hk : k < 4 := by omega
    let p : ℝ := (1 : ℝ) / (d : ℝ) - ((k : ℝ) + 2)
    let m : ℕ := d - (k + 2)
    have hm_sub : m - 1 = d - (k + 3) := by omega
    have h_a : HasDerivAt (fun y : ℝ => -(((d : ℝ) - 1)) * y ^ m)
        (-(((d : ℝ) - 1)) * ((m : ℝ) * t ^ (m - 1))) t :=
      (hasDerivAt_pow m t).const_mul (-(((d : ℝ) - 1)))
    have h_b : HasDerivAt (fun y : ℝ => (1 - y ^ d) ^ p)
        (-((d : ℝ) * t ^ (d - 1)) * p * (1 - t ^ d) ^ (p - 1)) t :=
      (hasDerivAt_one_sub_pow d t).rpow_const (Or.inl hne)
    have h_c : HasDerivAt (fun y : ℝ => (fermatP (d : ℝ) k).eval (y ^ d))
        ((Polynomial.derivative (fermatP (d : ℝ) k)).eval (t ^ d) * ((d : ℝ) * t ^ (d - 1))) t :=
      ((fermatP (d : ℝ) k).hasDerivAt (t ^ d)).comp t (hasDerivAt_pow d t)
    have h_ab : HasDerivAt (fun y : ℝ => -(((d : ℝ) - 1)) * y ^ m * (1 - y ^ d) ^ p)
        ((-(((d : ℝ) - 1)) * ((m : ℝ) * t ^ (m - 1))) * (1 - t ^ d) ^ p +
          (-(((d : ℝ) - 1)) * t ^ m) *
            (-((d : ℝ) * t ^ (d - 1)) * p * (1 - t ^ d) ^ (p - 1))) t :=
      h_a.mul h_b
    have h_abc : HasDerivAt
        (fun y : ℝ => -(((d : ℝ) - 1)) * y ^ m * (1 - y ^ d) ^ p *
          (fermatP (d : ℝ) k).eval (y ^ d))
        (((-(((d : ℝ) - 1)) * ((m : ℝ) * t ^ (m - 1))) * (1 - t ^ d) ^ p +
            (-(((d : ℝ) - 1)) * t ^ m) *
              (-((d : ℝ) * t ^ (d - 1)) * p * (1 - t ^ d) ^ (p - 1))) *
            (fermatP (d : ℝ) k).eval (t ^ d) +
          (-(((d : ℝ) - 1)) * t ^ m * (1 - t ^ d) ^ p) *
            ((Polynomial.derivative (fermatP (d : ℝ) k)).eval (t ^ d) *
              ((d : ℝ) * t ^ (d - 1)))) t :=
      h_ab.mul h_c
    have hfun : fermatSDeriv d (k + 2) =
        fun y : ℝ => -(((d : ℝ) - 1)) * y ^ m * (1 - y ^ d) ^ p *
          (fermatP (d : ℝ) k).eval (y ^ d) := rfl
    rw [hfun]
    refine h_abc.congr_deriv ?_
    have hp_sub : p - 1 = (1 : ℝ) / (d : ℝ) - (((k + 1 : ℕ) : ℝ) + 2) := by
      dsimp [p]; push_cast; ring
    have hrpow : (1 - t ^ d) ^ p = (1 - t ^ d) ^ (p - 1) * (1 - t ^ d) :=
      rpow_split_one_more hne
    have htm : t ^ m * t ^ (d - 1) = t ^ (m - 1) * t ^ d := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hm_cast : (m : ℝ) = (d : ℝ) - ((k : ℝ) + 2) := by
      dsimp [m]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hdp_val : (d : ℝ) * p = 1 - ((k : ℝ) + 2) * (d : ℝ) := by
      dsimp [p]; field_simp [hd0]
    dsimp only [fermatSDeriv]
    rw [← hp_sub, ← hm_sub, hrpow, hm_cast]
    simp only [fermatP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    calc ((-(((d : ℝ) - 1)) * (((d : ℝ) - ((k : ℝ) + 2)) * t ^ (m - 1))) *
              ((1 - t ^ d) ^ (p - 1) * (1 - t ^ d)) +
            (-(((d : ℝ) - 1)) * t ^ m) *
              (-((d : ℝ) * t ^ (d - 1)) * p * (1 - t ^ d) ^ (p - 1))) *
            (fermatP (d : ℝ) k).eval (t ^ d) +
          (-(((d : ℝ) - 1)) * t ^ m * ((1 - t ^ d) ^ (p - 1) * (1 - t ^ d))) *
            ((Polynomial.derivative (fermatP (d : ℝ) k)).eval (t ^ d) *
              ((d : ℝ) * t ^ (d - 1)))
        = -(((d : ℝ) - 1)) *
            ((((d : ℝ) - ((k : ℝ) + 2)) * t ^ (m - 1) * (1 - t ^ d) -
                (t ^ m * t ^ (d - 1)) * ((d : ℝ) * p)) *
              (1 - t ^ d) ^ (p - 1) * (fermatP (d : ℝ) k).eval (t ^ d) +
             (t ^ m * t ^ (d - 1)) * (1 - t ^ d) ^ (p - 1) * (1 - t ^ d) *
              ((d : ℝ) * (Polynomial.derivative (fermatP (d : ℝ) k)).eval (t ^ d))) := by ring
      _ = -(((d : ℝ) - 1)) * t ^ (m - 1) * (1 - t ^ d) ^ (p - 1) *
            ((((d : ℝ) - ((k : ℝ) + 2) + ((k : ℝ) + 1) * ((d : ℝ) + 1) * t ^ d) *
                (fermatP (d : ℝ) k).eval (t ^ d)) +
              (d : ℝ) * t ^ d * (1 - t ^ d) *
                (Polynomial.derivative (fermatP (d : ℝ) k)).eval (t ^ d)) := by
          rw [htm, hdp_val]; ring

/-- Uniform upper bound on `|fermatSDeriv d j t|` for `j ≤ 6` when `6 ≤ d`, `0 ≤ t ≤ 1`,
and `t ^ d ≤ 3 / 4`. -/
public noncomputable def fermatPolyBound (d : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.range 5, ∑ i ∈ Finset.range ((fermatP (d : ℝ) k).natDegree + 1),
    |(fermatP (d : ℝ) k).coeff i|

private lemma abs_fermatP_eval_le (d : ℕ) {k : ℕ} (hk : k < 5) {w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |(fermatP (d : ℝ) k).eval w| ≤ fermatPolyBound d := by
  rw [Polynomial.eval_eq_sum_range]
  calc |∑ i ∈ Finset.range ((fermatP (d : ℝ) k).natDegree + 1),
          (fermatP (d : ℝ) k).coeff i * w ^ i|
      ≤ ∑ i ∈ Finset.range ((fermatP (d : ℝ) k).natDegree + 1),
          |(fermatP (d : ℝ) k).coeff i * w ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range ((fermatP (d : ℝ) k).natDegree + 1),
          |(fermatP (d : ℝ) k).coeff i| := by
        refine Finset.sum_le_sum ?_
        intro i _
        rw [abs_mul, abs_of_nonneg (pow_nonneg hw0 i)]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hw0 hw1)
    _ ≤ fermatPolyBound d := by
        unfold fermatPolyBound
        have hmem : k ∈ Finset.range 5 := Finset.mem_range.mpr hk
        have hnonneg : ∀ r ∈ Finset.range 5,
            0 ≤ ∑ i ∈ Finset.range ((fermatP (d : ℝ) r).natDegree + 1),
              |(fermatP (d : ℝ) r).coeff i| :=
          fun r _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        linarith [Finset.single_le_sum hnonneg hmem]

private lemma rpow_sub_nat_bounds {u : ℝ} (hu_lo : (1 : ℝ) / 4 ≤ u) (hu_hi : u ≤ 1)
    (d m : ℕ) (hm : m ≤ 6) :
    u ^ ((1 : ℝ) / (d : ℝ) - (m : ℝ)) ≤ (4 : ℝ) ^ 6 := by
  have hu_pos : 0 < u := by linarith
  have h1 : u ^ ((1 : ℝ) / (d : ℝ) - (m : ℝ)) =
      u ^ ((1 : ℝ) / (d : ℝ)) / u ^ (m : ℝ) := Real.rpow_sub hu_pos _ _
  rw [h1, Real.rpow_natCast]
  have hnum : u ^ ((1 : ℝ) / (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one (le_of_lt hu_pos) hu_hi (by positivity)
  have hden : ((1 : ℝ) / 4) ^ 6 ≤ u ^ m := by
    calc ((1 : ℝ) / 4) ^ 6
        ≤ ((1 : ℝ) / 4) ^ m := by
          have : ((1 : ℝ) / 4) ^ 6 = ((1 : ℝ) / 4) ^ m * ((1 : ℝ) / 4) ^ (6 - m) := by
            rw [← pow_add, show m + (6 - m) = 6 by omega]
          rw [this]
          exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      _ ≤ u ^ m := pow_le_pow_left₀ (by norm_num) hu_lo m
  have hden_pos : 0 < u ^ m := pow_pos hu_pos m
  rw [div_le_iff₀ hden_pos]
  calc u ^ ((1 : ℝ) / (d : ℝ)) ≤ 1 := hnum
    _ = (4 : ℝ) ^ 6 * ((1 : ℝ) / 4) ^ 6 := by norm_num
    _ ≤ (4 : ℝ) ^ 6 * u ^ m := mul_le_mul_of_nonneg_left hden (by norm_num)

public noncomputable def sDerivBound (d : ℕ) : ℝ :=
  (d : ℝ) * (4 : ℝ) ^ 6 * fermatPolyBound d

public lemma sDerivBound_ge_one {d : ℕ} (hd : 6 ≤ d) : 1 ≤ sDerivBound d := by
  unfold sDerivBound fermatPolyBound
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hsum : 0 ≤ ∑ k ∈ Finset.range 5, ∑ i ∈ Finset.range ((fermatP (d : ℝ) k).natDegree + 1),
      |(fermatP (d : ℝ) k).coeff i| :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  nlinarith

private lemma abs_fermatSDeriv_le {d : ℕ} (hd : 6 ≤ d) {j : ℕ} (hj : j ≤ 6) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (htd : t ^ d ≤ 3 / 4) :
    |fermatSDeriv d j t| ≤ sDerivBound d := by
  have hu_lo : (1 : ℝ) / 4 ≤ 1 - t ^ d := by linarith
  have hu_hi : 1 - t ^ d ≤ 1 := by linarith [pow_nonneg ht0 d]
  have hpoly_pos : 1 ≤ fermatPolyBound d := by
    unfold fermatPolyBound
    have hsum : 0 ≤ ∑ k ∈ Finset.range 5, ∑ i ∈ Finset.range ((fermatP (d : ℝ) k).natDegree + 1),
        |(fermatP (d : ℝ) k).coeff i| :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  rcases j with _ | _ | k
  · -- j = 0
    dsimp [fermatSDeriv]
    rw [abs_of_nonneg (fermatS_nonneg d (by linarith))]
    exact le_trans (fermatS_le_one d ht0 (by linarith)) (sDerivBound_ge_one hd)
  · -- j = 1
    dsimp [fermatSDeriv]
    rw [abs_mul, abs_neg, abs_of_nonneg (pow_nonneg ht0 _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    have ht_pow : t ^ (d - 1) ≤ 1 := pow_le_one₀ ht0 ht1
    have hr := rpow_sub_nat_bounds hu_lo hu_hi d 1 (by omega)
    simp only [Nat.cast_one] at hr
    unfold sDerivBound
    have hprod1 : t ^ (d - 1) * (1 - t ^ d) ^ ((1 : ℝ) / (d : ℝ) - 1) ≤ 1 * (4 : ℝ) ^ 6 :=
      mul_le_mul ht_pow hr (Real.rpow_nonneg (by linarith) _) zero_le_one
    have hprod2 : (4 : ℝ) ^ 6 ≤ (d : ℝ) * (4 : ℝ) ^ 6 * fermatPolyBound d := by
      have : (1 : ℝ) ≤ (d : ℝ) * fermatPolyBound d := one_le_mul_of_one_le_of_one_le hd1 hpoly_pos
      nlinarith
    linarith
  · -- j = k + 2 ≤ 6 (k ≤ 4)
    have hk : k < 5 := by omega
    dsimp [fermatSDeriv]
    rw [abs_mul, abs_mul, abs_mul, abs_neg]
    have hd_sub : |((d : ℝ) - 1)| ≤ (d : ℝ) := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have ht_pow : |t ^ (d - (k + 2))| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg ht0 _)]
      exact pow_le_one₀ ht0 ht1
    have hr : |(1 - t ^ d) ^ ((1 : ℝ) / (d : ℝ) - ((k : ℝ) + 2))| ≤ (4 : ℝ) ^ 6 := by
      rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      have hcast : ((k : ℝ) + 2) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      exact rpow_sub_nat_bounds hu_lo hu_hi d (k + 2) (by omega)
    have hp := abs_fermatP_eval_le d hk (pow_nonneg ht0 d) (by linarith)
    unfold sDerivBound
    calc |((d : ℝ) - 1)| * |t ^ (d - (k + 2))| *
          |(1 - t ^ d) ^ ((1 : ℝ) / (d : ℝ) - ((k : ℝ) + 2))| *
          |(fermatP (d : ℝ) k).eval (t ^ d)|
        ≤ ((d : ℝ) * 1) * (4 : ℝ) ^ 6 * fermatPolyBound d := by
          refine mul_le_mul (mul_le_mul (mul_le_mul hd_sub ht_pow (abs_nonneg _) (by positivity))
            hr (abs_nonneg _) (by positivity)) hp (abs_nonneg _) (by positivity)
      _ = (d : ℝ) * (4 : ℝ) ^ 6 * fermatPolyBound d := by ring

/-! ### `3 × 3` Homogeneous Box Exclusion (`D₃`) -/

set_option maxHeartbeats 400000 in
/-- **`3 × 3` Homogeneous Determinant Box Exclusion (`D₃`):**
Cannot have 3 approximate rational points `(u_i / x_i, v_i / x_i)` to `s(t) = (1 - t^d)^{1/d}`
inside `[t₀, t₀ + δ]` (`0 < t₀`, `(t 2)^d ≤ 3 / 4`) when the concavity lower bound beats `2 η`
and the `δ³` upper bound times `X_hi³` is `< 1`. -/
public theorem no_three_points_in_d3_box {d : ℕ} (hd : 6 ≤ d)
    (x u v : Fin 3 → ℤ) {X_hi t₀ δ gap η : ℝ}
    (hx_pos : ∀ i, 1 ≤ x i) (hx_hi : ∀ i, (x i : ℝ) ≤ X_hi)
    (ht₀_pos : 0 < t₀) (hδ_pos : 0 < δ) (hgap_pos : 0 < gap) (hη_nonneg : 0 ≤ η)
    (ht_lo : t₀ ≤ (u 0 : ℝ) / (x 0 : ℝ))
    (ht01 : gap ≤ (u 1 : ℝ) / (x 1 : ℝ) - (u 0 : ℝ) / (x 0 : ℝ))
    (ht12 : gap ≤ (u 2 : ℝ) / (x 2 : ℝ) - (u 1 : ℝ) / (x 1 : ℝ))
    (ht_hi : (u 2 : ℝ) / (x 2 : ℝ) ≤ t₀ + δ)
    (ht_34 : ((u 2 : ℝ) / (x 2 : ℝ)) ^ d ≤ 3 / 4)
    (herr : ∀ i : Fin 3, |(v i : ℝ) / (x i : ℝ) - fermatS d ((u i : ℝ) / (x i : ℝ))| ≤ η)
    (h_lower : 2 * η < (((d - 1 : ℕ) : ℝ) / 4) * gap ^ 2 * t₀ ^ (d - 2))
    (h_upper : X_hi ^ 3 * (8 * (d : ℝ) * (t₀ + δ) ^ (d - 2) * δ ^ 3 + 2 * η * δ) < 1) :
    False := by
  let t : ℕ → ℝ := fun i =>
    if h : i < 3 then (u ⟨i, h⟩ : ℝ) / (x ⟨i, h⟩ : ℝ) else 0
  let s : Fin 3 → ℝ := fun i => (v i : ℝ) / (x i : ℝ)
  have ht0_eq : t 0 = (u 0 : ℝ) / (x 0 : ℝ) := by simp [t]
  have ht1_eq : t 1 = (u 1 : ℝ) / (x 1 : ℝ) := by simp [t]
  have ht2_eq : t 2 = (u 2 : ℝ) / (x 2 : ℝ) := by simp [t]
  have h01 : t 0 < t 1 := by linarith
  have h12 : t 1 < t 2 := by linarith
  have hderiv2 : ∀ j < 2, ∀ y ∈ Set.Icc (t 0) (t 2),
      HasDerivAt (fermatSDeriv d j) (fermatSDeriv d (j + 1) y) y := by
    intro j hj y hy
    apply hasDerivAt_fermatSDeriv hd j (by omega) y
    have hy0 : 0 ≤ y := by linarith [hy.1, ht0_eq ▸ ht_lo]
    have hyd : y ^ d ≤ (t 2) ^ d := pow_le_pow_left₀ hy0 hy.2 d
    linarith [ht2_eq ▸ ht_34]
  have hmono2 : ∀ i < 2, t i < t (i + 1) := by
    intro i hi
    rcases i with _ | _ | i
    · exact h01
    · exact h12
    · omega
  obtain ⟨ξ, hξ, hdd⟩ := exists_divDiffSlice_eq_deriv_div_factorial
    (fermatSDeriv d) 2 hderiv2 t (le_refl _) (le_refl _) hmono2
  let A_true : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k =>
    match k.1 with
    | 0 => 1
    | 1 => t i.1
    | _ => fermatS d (t i.1)
  let A_pert : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k =>
    match k.1 with
    | 0 => 1
    | 1 => t i.1
    | _ => s i
  have hA_true_det : A_true.det =
      (t 1 - t 0) * (t 2 - t 0) * (t 2 - t 1) * (fermatSDeriv d 2 ξ / 2) := by
    have hfac := det_eval_eq_prod_diff_mul_det_divDiff (n := 3) (by omega)
      (fun k y => match k.1 with | 0 => 1 | 1 => y | _ => fermatS d y) t hmono2
    have hA_eq : A_true = Matrix.of fun (i k : Fin 3) =>
        (match k.1 with | 0 => (1 : ℝ) | 1 => t i.1 | _ => fermatS d (t i.1)) := rfl
    rw [hA_eq, hfac]
    have hprod : (∏ r : Fin 3, ∏ l ∈ Finset.range r.1, (t r.1 - t l)) =
        (t 1 - t 0) * (t 2 - t 0) * (t 2 - t 1) := by
      simp [Fin.prod_univ_three, Finset.prod_range_succ]
      ring
    have hD : (Matrix.of fun (r k : Fin 3) =>
        divDiffSlice (fun y => match k.1 with | 0 => 1 | 1 => y | _ => fermatS d y) t r.1 0).det =
        divDiffSlice (fermatS d) t 2 0 := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        divDiffSlice]
      have hne10 : t 1 - t 0 ≠ 0 := by linarith
      have hne21 : t 2 - t 1 ≠ 0 := by linarith
      field_simp [hne10, hne21]
      ring
    rw [hprod, hD]
    have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    have h0 : fermatSDeriv d 0 = fermatS d := rfl
    rw [← h0, hdd, hfac2]
  have hξ0 : t₀ ≤ ξ := le_trans (ht0_eq ▸ ht_lo) hξ.1
  have hξ_hi : ξ ≤ t₀ + δ := le_trans hξ.2 (ht2_eq ▸ ht_hi)
  have hξ_34 : ξ ^ d ≤ 3 / 4 := by
    calc ξ ^ d ≤ (t 2) ^ d := pow_le_pow_left₀ (by linarith) hξ.2 d
      _ ≤ 3 / 4 := ht2_eq ▸ ht_34
  have huξ_lo : (1 : ℝ) / 4 ≤ 1 - ξ ^ d := by linarith
  have huξ_hi : 1 - ξ ^ d ≤ 1 := by linarith [pow_nonneg (show 0 ≤ ξ by linarith) d]
  have hf2_abs : |fermatSDeriv d 2 ξ| =
      ((d - 1 : ℕ) : ℝ) * ξ ^ (d - 2) * (1 - ξ ^ d) ^ ((1 : ℝ) / (d : ℝ) - 2) := by
    dsimp [fermatSDeriv]
    simp only [fermatP, Polynomial.eval_one, mul_one, Nat.cast_zero, zero_add]
    rw [abs_mul, abs_mul, abs_neg]
    have hcast : ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (pow_nonneg (by linarith) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hf2_lo : (((d - 1 : ℕ) : ℝ) / 2) * t₀ ^ (d - 2) ≤ |fermatSDeriv d 2 ξ| := by
    rw [hf2_abs]
    have hr_lo : (1 : ℝ) / 2 ≤ (1 - ξ ^ d) ^ ((1 : ℝ) / (d : ℝ) - 2) := by
      have h1 : (1 - ξ ^ d) ^ ((1 : ℝ) / (d : ℝ) - 2) =
          (fermatS d ξ) / (1 - ξ ^ d) ^ (2 : ℕ) := by
        unfold fermatS
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_sub (by linarith), Real.rpow_natCast]
      rw [h1]
      have hd3 : 3 ≤ d := by omega
      have hf_half : (1 : ℝ) / 2 ≤ fermatS d ξ :=
        half_le_of_eighth_le_pow hd3 (fermatS_nonneg d (by linarith))
          (by rw [fermatS_pow_d (by omega) (by linarith)]; linarith)
      have hden_le : (1 - ξ ^ d) ^ (2 : ℕ) ≤ 1 := pow_le_one₀ (by linarith) huξ_hi
      have hden_pos : 0 < (1 - ξ ^ d) ^ (2 : ℕ) := pow_pos (by linarith) 2
      rw [le_div_iff₀ hden_pos]
      nlinarith
    have ht_pow : t₀ ^ (d - 2) ≤ ξ ^ (d - 2) :=
      pow_le_pow_left₀ (le_of_lt ht₀_pos) hξ0 (d - 2)
    calc (((d - 1 : ℕ) : ℝ) / 2) * t₀ ^ (d - 2)
        = ((d - 1 : ℕ) : ℝ) * t₀ ^ (d - 2) * ((1 : ℝ) / 2) := by ring
      _ ≤ ((d - 1 : ℕ) : ℝ) * ξ ^ (d - 2) * (1 - ξ ^ d) ^ ((1 : ℝ) / (d : ℝ) - 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ht_pow (Nat.cast_nonneg _))
            hr_lo (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
  have hf2_hi : |fermatSDeriv d 2 ξ| ≤ 16 * (d : ℝ) * (t₀ + δ) ^ (d - 2) := by
    rw [hf2_abs]
    have hr_hi : (1 - ξ ^ d) ^ ((1 : ℝ) / (d : ℝ) - 2) ≤ 16 := by
      have h1 : (1 - ξ ^ d) ^ ((1 : ℝ) / (d : ℝ) - 2) =
          (fermatS d ξ) / (1 - ξ ^ d) ^ (2 : ℕ) := by
        unfold fermatS
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_sub (by linarith), Real.rpow_natCast]
      rw [h1]
      have hf1 : fermatS d ξ ≤ 1 := fermatS_le_one d (by linarith) (by linarith)
      have hden_lo : ((1 : ℝ) / 4) ^ 2 ≤ (1 - ξ ^ d) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) huξ_lo 2
      have hden_pos : 0 < (1 - ξ ^ d) ^ (2 : ℕ) := pow_pos (by linarith) 2
      rw [div_le_iff₀ hden_pos]
      nlinarith
    have ht_pow : ξ ^ (d - 2) ≤ (t₀ + δ) ^ (d - 2) :=
      pow_le_pow_left₀ (by linarith) hξ_hi (d - 2)
    have hd_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
    calc ((d - 1 : ℕ) : ℝ) * ξ ^ (d - 2) * (1 - ξ ^ d) ^ ((1 : ℝ) / (d : ℝ) - 2)
        ≤ (d : ℝ) * (t₀ + δ) ^ (d - 2) * 16 := by
          refine mul_le_mul (mul_le_mul hd_le ht_pow (pow_nonneg (by linarith) _) (by positivity))
            hr_hi (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = 16 * (d : ℝ) * (t₀ + δ) ^ (d - 2) := by ring
  have hpert_diff : |A_pert.det - A_true.det| ≤ 2 * η * (t 2 - t 0) := by
    let e0 : ℝ := s 0 - fermatS d (t 0)
    let e1 : ℝ := s 1 - fermatS d (t 1)
    let e2 : ℝ := s 2 - fermatS d (t 2)
    have hdet_eq : A_pert.det - A_true.det =
        e0 * (t 2 - t 1) + e1 * (t 0 - t 2) + e2 * (t 1 - t 0) := by
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      simp only [A_pert, A_true, Matrix.of_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, e0, e1, e2]
      ring
    have he0 : |e0| ≤ η := by simpa [e0, s, ht0_eq] using herr 0
    have he1 : |e1| ≤ η := by simpa [e1, s, ht1_eq] using herr 1
    have he2 : |e2| ≤ η := by simpa [e2, s, ht2_eq] using herr 2
    rw [hdet_eq]
    calc |e0 * (t 2 - t 1) + e1 * (t 0 - t 2) + e2 * (t 1 - t 0)|
        ≤ |e0 * (t 2 - t 1)| + |e1 * (t 0 - t 2)| + |e2 * (t 1 - t 0)| := by
          linarith [abs_add_le (e0 * (t 2 - t 1) + e1 * (t 0 - t 2)) (e2 * (t 1 - t 0)),
            abs_add_le (e0 * (t 2 - t 1)) (e1 * (t 0 - t 2))]
      _ = |e0| * (t 2 - t 1) + |e1| * (t 2 - t 0) + |e2| * (t 1 - t 0) := by
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_pos (by linarith : 0 < t 2 - t 1),
            abs_of_neg (by linarith : t 0 - t 2 < 0),
            abs_of_pos (by linarith : 0 < t 1 - t 0)]
          ring
      _ ≤ η * (t 2 - t 1) + η * (t 2 - t 0) + η * (t 1 - t 0) :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_right he0 (by linarith))
            (mul_le_mul_of_nonneg_right he1 (by linarith)))
            (mul_le_mul_of_nonneg_right he2 (by linarith))
      _ = 2 * η * (t 2 - t 0) := by ring
  let M_int : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i k =>
    match k.1 with
    | 0 => x i
    | 1 => u i
    | _ => v i
  have hM_cast : ((M_int.det : ℤ) : ℝ) = (∏ i : Fin 3, (x i : ℝ)) * A_pert.det := by
    let M_real : Matrix (Fin 3) (Fin 3) ℝ := M_int.map (fun z : ℤ => (z : ℝ))
    rw [int_cast_det M_int]
    have hdiag : M_real = Matrix.diagonal (fun i : Fin 3 => (x i : ℝ)) * A_pert := by
      ext i k
      rw [Matrix.diagonal_mul]
      have hxi_ne : (x i : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hx_pos i
        linarith
      rcases k with ⟨kv, hkv⟩
      interval_cases kv
      · change ((x i : ℤ) : ℝ) = (x i : ℝ) * 1; ring
      · change ((u i : ℤ) : ℝ) = (x i : ℝ) * t i.1
        simp only [t, i.2, ↓reduceDIte, Fin.eta, mul_div_cancel₀ _ hxi_ne]
      · change ((v i : ℤ) : ℝ) = (x i : ℝ) * s i
        simp only [s, mul_div_cancel₀ _ hxi_ne]
    change M_real.det = _
    rw [hdiag, Matrix.det_mul, Matrix.det_diagonal]
  have ht20_pos : 0 < t 2 - t 0 := by linarith
  have hA_true_lo : (((d - 1 : ℕ) : ℝ) / 4) * gap ^ 2 * t₀ ^ (d - 2) * (t 2 - t 0) ≤
      |A_true.det| := by
    rw [hA_true_det, abs_mul, abs_mul, abs_mul, abs_div,
      abs_of_pos (by linarith : 0 < t 1 - t 0),
      abs_of_pos ht20_pos,
      abs_of_pos (by linarith : 0 < t 2 - t 1),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hgap1 : gap ≤ t 1 - t 0 := by simpa [ht0_eq, ht1_eq] using ht01
    have hgap2 : gap ≤ t 2 - t 1 := by simpa [ht1_eq, ht2_eq] using ht12
    have hgap_prod : gap ^ 2 ≤ (t 1 - t 0) * (t 2 - t 1) := by
      rw [sq]; exact mul_le_mul hgap1 hgap2 (le_of_lt hgap_pos) (by linarith)
    calc (((d - 1 : ℕ) : ℝ) / 4) * gap ^ 2 * t₀ ^ (d - 2) * (t 2 - t 0)
        = gap ^ 2 * (t 2 - t 0) * ((((d - 1 : ℕ) : ℝ) / 2) * t₀ ^ (d - 2) / 2) := by ring
      _ ≤ ((t 1 - t 0) * (t 2 - t 1)) * (t 2 - t 0) * (|fermatSDeriv d 2 ξ| / 2) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_right hgap_prod (le_of_lt ht20_pos))
            (div_le_div_of_nonneg_right hf2_lo (by norm_num))
            (by positivity) (by positivity)
      _ = (t 1 - t 0) * (t 2 - t 0) * (t 2 - t 1) * (|fermatSDeriv d 2 ξ| / 2) := by ring
  have hA_pert_pos : 0 < |A_pert.det| := by
    have htri : |A_true.det| - |A_pert.det - A_true.det| ≤ |A_pert.det| := by
      have := abs_add_le A_pert.det (A_true.det - A_pert.det)
      have hsub : A_pert.det + (A_true.det - A_pert.det) = A_true.det := by ring
      rw [hsub, abs_sub_comm] at this
      linarith
    have hstrict : 2 * η * (t 2 - t 0) <
        (((d - 1 : ℕ) : ℝ) / 4) * gap ^ 2 * t₀ ^ (d - 2) * (t 2 - t 0) :=
      mul_lt_mul_of_pos_right h_lower ht20_pos
    linarith
  have ht_span_le : t 2 - t 0 ≤ δ := by
    have h0 := ht0_eq ▸ ht_lo
    have h2 := ht2_eq ▸ ht_hi
    linarith
  have hA_true_hi : |A_true.det| ≤ 8 * (d : ℝ) * (t₀ + δ) ^ (d - 2) * δ ^ 3 := by
    rw [hA_true_det, abs_mul, abs_mul, abs_mul, abs_div,
      abs_of_pos (by linarith : 0 < t 1 - t 0),
      abs_of_pos ht20_pos,
      abs_of_pos (by linarith : 0 < t 2 - t 1),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hd1 : t 1 - t 0 ≤ δ := by linarith
    have hd2 : t 2 - t 1 ≤ δ := by linarith
    have hprod_δ : (t 1 - t 0) * (t 2 - t 0) * (t 2 - t 1) ≤ δ ^ 3 := by
      calc (t 1 - t 0) * (t 2 - t 0) * (t 2 - t 1)
          ≤ (δ * δ) * δ := mul_le_mul
              (mul_le_mul hd1 ht_span_le (le_of_lt ht20_pos) (le_of_lt hδ_pos))
              hd2 (by linarith) (by positivity)
        _ = δ ^ 3 := by ring
    calc (t 1 - t 0) * (t 2 - t 0) * (t 2 - t 1) * (|fermatSDeriv d 2 ξ| / 2)
        ≤ δ ^ 3 * (16 * (d : ℝ) * (t₀ + δ) ^ (d - 2) / 2) := by
          refine mul_le_mul hprod_δ (div_le_div_of_nonneg_right hf2_hi (by norm_num))
            (by positivity) (by positivity)
      _ = 8 * (d : ℝ) * (t₀ + δ) ^ (d - 2) * δ ^ 3 := by ring
  have hA_pert_hi : |A_pert.det| ≤ 8 * (d : ℝ) * (t₀ + δ) ^ (d - 2) * δ ^ 3 + 2 * η * δ := by
    have htri : |A_pert.det| ≤ |A_true.det| + |A_pert.det - A_true.det| := by
      calc |A_pert.det| = |A_true.det + (A_pert.det - A_true.det)| := by ring_nf
        _ ≤ |A_true.det| + |A_pert.det - A_true.det| := abs_add_le _ _
    have hpert_δ : 2 * η * (t 2 - t 0) ≤ 2 * η * δ :=
      mul_le_mul_of_nonneg_left ht_span_le (by positivity)
    linarith
  have hx_prod_pos : 0 < ∏ i : Fin 3, (x i : ℝ) := by
    refine Finset.prod_pos ?_
    intro i _
    have : (1 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hx_pos i
    linarith
  have hx_prod_hi : (∏ i : Fin 3, (x i : ℝ)) ≤ X_hi ^ 3 := by
    have hX0 : 0 ≤ X_hi := le_trans zero_le_one
      (le_trans (by exact_mod_cast hx_pos 0) (hx_hi 0))
    have h := finset_prod_abs_le_pow Finset.univ (fun i : Fin 3 => (x i : ℝ)) hX0 ?_
    · rw [abs_of_pos hx_prod_pos, Finset.card_univ, Fintype.card_fin] at h
      exact h
    · intro i _
      have hxi0 : 0 ≤ (x i : ℝ) := le_trans zero_le_one (by exact_mod_cast hx_pos i)
      rw [abs_of_nonneg hxi0]
      exact hx_hi i
  obtain ⟨d3_int, hd3_cast⟩ : ∃ d3_int : ℤ,
      (d3_int : ℝ) = (∏ i : Fin 3, (x i : ℝ)) * A_pert.det :=
    ⟨M_int.det, hM_cast⟩
  have hM_pos : 0 < |(d3_int : ℝ)| := by
    rw [hd3_cast, abs_mul, abs_of_pos hx_prod_pos]
    exact mul_pos hx_prod_pos hA_pert_pos
  have hM_lt1 : |(d3_int : ℝ)| < 1 := by
    rw [hd3_cast, abs_mul, abs_of_pos hx_prod_pos]
    have hX1 : (1 : ℝ) ≤ X_hi := le_trans (by exact_mod_cast hx_pos 0) (hx_hi 0)
    calc (∏ i : Fin 3, (x i : ℝ)) * |A_pert.det|
        ≤ X_hi ^ 3 * (8 * (d : ℝ) * (t₀ + δ) ^ (d - 2) * δ ^ 3 + 2 * η * δ) :=
          mul_le_mul hx_prod_hi hA_pert_hi (abs_nonneg _) (by positivity)
      _ < 1 := h_upper
  have hne0 : d3_int ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, abs_zero] at hM_pos
    exact lt_irrefl 0 hM_pos
  have hge1 : (1 : ℝ) ≤ |(d3_int : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne0
  linarith

/-! ### `6 × 6` Homogeneous Quadratic Box Exclusion (`D₆`) -/

/-- Explicit derivative chains `Ψ d k j t` (`k : Fin 6`, `0 ≤ j ≤ 6`) for the 6 basis functions
`1, t, t², s(t), t s(t), s(t)²`. -/
private noncomputable def fermatBasisDeriv (d : ℕ) (k : Fin 6) (j : ℕ) (t : ℝ) : ℝ :=
  match k.1 with
  | 0 => if j = 0 then 1 else 0
  | 1 => if j = 0 then t else if j = 1 then 1 else 0
  | 2 => if j = 0 then t ^ 2 else if j = 1 then 2 * t else if j = 2 then 2 else 0
  | 3 => fermatSDeriv d j t
  | 4 => t * fermatSDeriv d j t + (if j = 0 then 0 else (j : ℝ) * fermatSDeriv d (j - 1) t)
  | _ => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * fermatSDeriv d i t * fermatSDeriv d (j - i) t

private lemma fermatBasisDeriv_zero (d : ℕ) (k : Fin 6) (t : ℝ) :
    fermatBasisDeriv d k 0 t =
      match k.1 with
      | 0 => 1
      | 1 => t
      | 2 => t ^ 2
      | 3 => fermatS d t
      | 4 => t * fermatS d t
      | _ => (fermatS d t) ^ 2 := by
  fin_cases k <;> simp [fermatBasisDeriv, fermatSDeriv, sq]

private lemma hasDerivAt_leibniz_sq {d : ℕ} (hd : 6 ≤ d) (j : ℕ) (hj : j < 6)
    (t : ℝ) (hpos : 0 < 1 - t ^ d) :
    HasDerivAt
      (fun y => ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * fermatSDeriv d i y * fermatSDeriv d (j - i) y)
      (∑ i ∈ Finset.range (j + 2),
        ((j + 1).choose i : ℝ) * fermatSDeriv d i t * fermatSDeriv d (j + 1 - i) t) t := by
  have hsum := HasDerivAt.sum (u := Finset.range (j + 1))
    (A := fun i y => (j.choose i : ℝ) * fermatSDeriv d i y * fermatSDeriv d (j - i) y)
    (A' := fun i =>
      ((j.choose i : ℝ) * fermatSDeriv d (i + 1) t) * fermatSDeriv d (j - i) t +
      ((j.choose i : ℝ) * fermatSDeriv d i t) * fermatSDeriv d (j - i + 1) t)
    (x := t) (fun i hi => by
      rw [Finset.mem_range] at hi
      exact ((hasDerivAt_fermatSDeriv hd i (by omega) t hpos).const_mul (j.choose i : ℝ)).mul
        (hasDerivAt_fermatSDeriv hd (j - i) (by omega) t hpos))
  have hfun : (fun y => ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * fermatSDeriv d i y * fermatSDeriv d (j - i) y) =
      (∑ i ∈ Finset.range (j + 1),
        fun y => (j.choose i : ℝ) * fermatSDeriv d i y * fermatSDeriv d (j - i) y) := by
    ext y; simp
  rw [hfun]
  refine hsum.congr_deriv ?_
  rcases j with _ | _ | _ | _ | _ | _ | j
  · simp [Finset.sum_range_succ, Nat.choose]; ring
  · simp [Finset.sum_range_succ, Nat.choose]; ring
  · simp [Finset.sum_range_succ, Nat.choose]; ring
  · simp [Finset.sum_range_succ, Nat.choose]; ring
  · simp [Finset.sum_range_succ, Nat.choose]; ring
  · simp [Finset.sum_range_succ, Nat.choose]; ring
  · omega

private lemma hasDerivAt_fermatBasisDeriv {d : ℕ} (hd : 6 ≤ d) (k : Fin 6) :
    ∀ j < 6, ∀ t : ℝ, 0 < 1 - t ^ d →
      HasDerivAt (fermatBasisDeriv d k j) (fermatBasisDeriv d k (j + 1) t) t := by
  intro j hj t hpos
  rcases k with ⟨kv, hkv⟩
  interval_cases kv
  · -- k = 0
    rcases j with _ | m
    · exact hasDerivAt_const t (1 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)
  · -- k = 1
    rcases j with _ | _ | m
    · exact hasDerivAt_id' t
    · exact hasDerivAt_const t (1 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)
  · -- k = 2
    rcases j with _ | _ | _ | m
    · refine (hasDerivAt_pow 2 t).congr_deriv ?_
      change ((2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t
      push_cast; ring
    · refine ((hasDerivAt_id' t).const_mul (2 : ℝ)).congr_deriv ?_
      change (2 : ℝ) * 1 = 2
      ring
    · exact hasDerivAt_const t (2 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)
  · -- k = 3
    exact hasDerivAt_fermatSDeriv hd j hj t hpos
  · -- k = 4
    rcases j with _ | m
    · have h := ((hasDerivAt_id' t).mul (hasDerivAt_fermatSDeriv hd 0 hj t hpos)).add
        (hasDerivAt_const t (0 : ℝ))
      refine h.congr_deriv ?_
      change (1 : ℝ) * fermatSDeriv d 0 t + t * fermatSDeriv d 1 t + 0 =
        t * fermatSDeriv d 1 t + ((1 : ℕ) : ℝ) * fermatSDeriv d 0 t
      push_cast; ring
    · change HasDerivAt
        (fun y : ℝ => y * fermatSDeriv d (m + 1) y + (((m + 1 : ℕ) : ℝ) * fermatSDeriv d m y))
        (t * fermatSDeriv d (m + 2) t + (((m + 2 : ℕ) : ℝ) * fermatSDeriv d (m + 1) t)) t
      have h1 := (hasDerivAt_id' t).mul (hasDerivAt_fermatSDeriv hd (m + 1) hj t hpos)
      have h2 := (hasDerivAt_fermatSDeriv hd m (by omega) t hpos).const_mul ((m + 1 : ℕ) : ℝ)
      refine (h1.add h2).congr_deriv ?_
      push_cast; ring
  · -- k = 5
    exact hasDerivAt_leibniz_sq hd j hj t hpos

/-- Explicit uniform bound on `|fermatBasisDeriv d k j t|` for `k : Fin 6`, `j ≤ 6`,
`t ∈ [0, 1]` with `t^d ≤ 3 / 4`. -/
public noncomputable def basisDerivBound (d : ℕ) : ℝ :=
  64 * (sDerivBound d) ^ 2

public lemma basisDerivBound_ge_one {d : ℕ} (hd : 6 ≤ d) : 1 ≤ basisDerivBound d := by
  unfold basisDerivBound
  have h1 := sDerivBound_ge_one hd
  nlinarith

private lemma abs_fermatBasisDeriv_le {d : ℕ} (hd : 6 ≤ d) (k : Fin 6) {j : ℕ} (hj : j ≤ 6)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (htd : t ^ d ≤ 3 / 4) :
    |fermatBasisDeriv d k j t| ≤ basisDerivBound d := by
  have hB1 : 1 ≤ sDerivBound d := sDerivBound_ge_one hd
  have hBs : ∀ i ≤ 6, |fermatSDeriv d i t| ≤ sDerivBound d :=
    fun i hi => abs_fermatSDeriv_le hd hi ht0 ht1 htd
  unfold basisDerivBound
  rcases k with ⟨kv, hkv⟩
  interval_cases kv
  · change |if j = 0 then (1 : ℝ) else 0| ≤ 64 * sDerivBound d ^ 2
    split_ifs <;> norm_num <;> nlinarith
  · change |if j = 0 then t else if j = 1 then 1 else 0| ≤ 64 * sDerivBound d ^ 2
    split_ifs
    · rw [abs_of_nonneg ht0]; nlinarith
    · norm_num; nlinarith
    · norm_num; nlinarith
  · change |if j = 0 then t ^ 2 else if j = 1 then 2 * t else if j = 2 then 2 else 0| ≤
        64 * sDerivBound d ^ 2
    split_ifs
    · rw [abs_of_nonneg (pow_nonneg ht0 2)]
      have : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
      nlinarith
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg ht0]
      nlinarith
    · norm_num; nlinarith
    · norm_num; nlinarith
  · change |fermatSDeriv d j t| ≤ 64 * sDerivBound d ^ 2
    have h := hBs j hj
    nlinarith
  · change |t * fermatSDeriv d j t +
        (if j = 0 then 0 else (j : ℝ) * fermatSDeriv d (j - 1) t)| ≤ 64 * sDerivBound d ^ 2
    split_ifs with hj0
    · simp only [add_zero]
      rw [abs_mul, abs_of_nonneg ht0]
      have h := hBs j hj
      have : t * |fermatSDeriv d j t| ≤ 1 * sDerivBound d :=
        mul_le_mul ht1 h (abs_nonneg _) zero_le_one
      nlinarith
    · have h1 : |t * fermatSDeriv d j t| ≤ sDerivBound d := by
        rw [abs_mul, abs_of_nonneg ht0]
        exact le_trans (mul_le_of_le_one_left (abs_nonneg _) ht1) (hBs j hj)
      have h2 : |(j : ℝ) * fermatSDeriv d (j - 1) t| ≤ 6 * sDerivBound d := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        have hj6 : (j : ℝ) ≤ 6 := by exact_mod_cast hj
        exact mul_le_mul hj6 (hBs (j - 1) (by omega)) (abs_nonneg _) (by norm_num)
      have h3 := abs_add_le (t * fermatSDeriv d j t) ((j : ℝ) * fermatSDeriv d (j - 1) t)
      nlinarith
  · change |∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * fermatSDeriv d i t * fermatSDeriv d (j - i) t| ≤ 64 * sDerivBound d ^ 2
    calc |∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * fermatSDeriv d i t * fermatSDeriv d (j - i) t|
        ≤ ∑ i ∈ Finset.range (j + 1),
            |(j.choose i : ℝ) * fermatSDeriv d i t * fermatSDeriv d (j - i) t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (sDerivBound d) ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro i hi
          rw [Finset.mem_range] at hi
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [sq]
          exact mul_le_mul (hBs i (by omega)) (hBs (j - i) (by omega)) (abs_nonneg _) (by linarith)
      _ = ((∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ))) * (sDerivBound d) ^ 2 := by
          rw [← Finset.sum_mul]
      _ ≤ 64 * (sDerivBound d) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hchoose : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
            exact_mod_cast Nat.sum_range_choose j
          rw [hchoose]
          have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 6 := by
            have hsplit : (2 : ℝ) ^ 6 = (2 : ℝ) ^ j * (2 : ℝ) ^ (6 - j) := by
              rw [← pow_add, show j + (6 - j) = 6 by omega]
            rw [hsplit]
            have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 - j) := one_le_pow₀ (by norm_num)
            nlinarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
          norm_num at this ⊢
          exact this

/-- Closed-form algebraic evaluation of the `6 × 6` Wronskian matrix `(fermatBasisDeriv d k r t)`. -/
private lemma det_fermatBasisDeriv_eq_wronskian {d : ℕ} (hd : 6 ≤ d) {t : ℝ}
    (_ht_pos : 0 < t) (htd : t ^ d < 1) :
    (Matrix.of fun (r k : Fin 6) => fermatBasisDeriv d k r.1 t).det =
      4 * ((d : ℝ) - 1) ^ 4 * ((d : ℝ) - 2) * ((d : ℝ) + 1) * (2 * (d : ℝ) - 1) *
        (fermatS d t) ^ 4 * ((1 - t ^ d) ^ (11 : ℕ))⁻¹ *
        t ^ (4 * d - 11) * (1 + t ^ d) * (1 - 2 * t ^ d) * (2 - t ^ d) := by
  let s0 := fermatSDeriv d 0 t
  let s1 := fermatSDeriv d 1 t
  let s2 := fermatSDeriv d 2 t
  let s3 := fermatSDeriv d 3 t
  let s4 := fermatSDeriv d 4 t
  let s5 := fermatSDeriv d 5 t
  have hlap : (Matrix.of fun (r k : Fin 6) => fermatBasisDeriv d k r.1 t).det =
      4 * s2 * (40 * s3 ^ 3 - 45 * s2 * s3 * s4 + 9 * s2 ^ 2 * s5) := by
    rw [Matrix.det_succ_column_zero]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply,
      Fin.val_zero, Fin.val_succ, fermatBasisDeriv]
    norm_num
    rw [Matrix.det_succ_column_zero]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.submatrix_apply,
      Fin.val_zero, Fin.val_succ]
    norm_num
    rw [Matrix.det_succ_column_zero]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.submatrix_apply,
      Fin.val_zero, Fin.val_succ]
    norm_num
    rw [Matrix.det_fin_three]
    dsimp [Matrix.submatrix_apply, Matrix.of_apply, fermatBasisDeriv]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    have hc31 : Nat.choose 3 1 = 3 := by decide
    have hc32 : Nat.choose 3 2 = 3 := by decide
    have hc41 : Nat.choose 4 1 = 4 := by decide
    have hc42 : Nat.choose 4 2 = 6 := by decide
    have hc43 : Nat.choose 4 3 = 4 := by decide
    have hc51 : Nat.choose 5 1 = 5 := by decide
    have hc52 : Nat.choose 5 2 = 10 := by decide
    have hc53 : Nat.choose 5 3 = 10 := by decide
    have hc54 : Nat.choose 5 4 = 5 := by decide
    simp only [Nat.choose_zero_right, Nat.choose_self, hc31, hc32, hc41, hc42, hc43,
      hc51, hc52, hc53, hc54]
    norm_num
    dsimp [s0, s1, s2, s3, s4, s5]
    ring
  rw [hlap]
  have hu_pos : 0 < 1 - t ^ d := by linarith
  have hu_ne : 1 - t ^ d ≠ 0 := ne_of_gt hu_pos
  have hrpow_split : ∀ m : ℕ,
      (1 - t ^ d) ^ ((1 : ℝ) / (d : ℝ) - (m : ℝ)) =
      (fermatS d t) * ((1 - t ^ d) ^ m)⁻¹ := by
    intro m
    unfold fermatS
    rw [Real.rpow_sub hu_pos, Real.rpow_natCast, div_eq_mul_inv]
  have hs2 : s2 = -(((d : ℝ) - 1)) * t ^ (d - 2) * (fermatS d t) * ((1 - t ^ d) ^ 2)⁻¹ := by
    dsimp [s2, fermatSDeriv]
    have h2 : (1 : ℝ) / (d : ℝ) - ((0 : ℕ) : ℝ) - 2 = (1 : ℝ) / (d : ℝ) - ((2 : ℕ) : ℝ) := by norm_num
    have h2' : ((0 : ℕ) : ℝ) + 2 = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2', hrpow_split 2]
    simp [fermatP]
    ring
  have hs3 : s3 = -(((d : ℝ) - 1)) * t ^ (d - 3) * (fermatS d t) * ((1 - t ^ d) ^ 3)⁻¹ *
      (fermatP (d : ℝ) 1).eval (t ^ d) := by
    dsimp [s3, fermatSDeriv]
    have h3 : ((1 : ℕ) : ℝ) + 2 = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, hrpow_split 3]
    ring
  have hs4 : s4 = -(((d : ℝ) - 1)) * t ^ (d - 4) * (fermatS d t) * ((1 - t ^ d) ^ 4)⁻¹ *
      (fermatP (d : ℝ) 2).eval (t ^ d) := by
    dsimp [s4, fermatSDeriv]
    rw [show (2 : ℝ) + 2 = ((4 : ℕ) : ℝ) by norm_num, hrpow_split 4]
    ring
  have hs5 : s5 = -(((d : ℝ) - 1)) * t ^ (d - 5) * (fermatS d t) * ((1 - t ^ d) ^ 5)⁻¹ *
      (fermatP (d : ℝ) 3).eval (t ^ d) := by
    dsimp [s5, fermatSDeriv]
    rw [show (3 : ℝ) + 2 = ((5 : ℕ) : ℝ) by norm_num, hrpow_split 5]
    ring
  rw [hs2, hs3, hs4, hs5]
  have ht_A : t ^ (d - 2) * (t ^ (d - 3)) ^ 3 = t ^ (4 * d - 11) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have ht_B : (t ^ (d - 2)) ^ 2 * t ^ (d - 3) * t ^ (d - 4) = t ^ (4 * d - 11) := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have ht_C : (t ^ (d - 2)) ^ 3 * t ^ (d - 5) = t ^ (4 * d - 11) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  let u : ℝ := 1 - t ^ d
  have hu_ne' : u ≠ 0 := hu_ne
  have hu_A : (u ^ 2)⁻¹ * ((u ^ 3)⁻¹) ^ 3 = (u ^ 11)⁻¹ := by
    field_simp [hu_ne']
  have hu_B : ((u ^ 2)⁻¹) ^ 2 * (u ^ 3)⁻¹ * (u ^ 4)⁻¹ = (u ^ 11)⁻¹ := by
    field_simp [hu_ne']
  have hu_C : ((u ^ 2)⁻¹) ^ 3 * (u ^ 5)⁻¹ = (u ^ 11)⁻¹ := by
    field_simp [hu_ne']
  have hfactor :
      4 * (-(((d : ℝ) - 1)) * t ^ (d - 2) * fermatS d t * (u ^ 2)⁻¹) *
        (40 * (-(((d : ℝ) - 1)) * t ^ (d - 3) * fermatS d t * (u ^ 3)⁻¹ *
            (fermatP (d : ℝ) 1).eval (t ^ d)) ^ 3 -
         45 * (-(((d : ℝ) - 1)) * t ^ (d - 2) * fermatS d t * (u ^ 2)⁻¹) *
            (-(((d : ℝ) - 1)) * t ^ (d - 3) * fermatS d t * (u ^ 3)⁻¹ *
              (fermatP (d : ℝ) 1).eval (t ^ d)) *
            (-(((d : ℝ) - 1)) * t ^ (d - 4) * fermatS d t * (u ^ 4)⁻¹ *
              (fermatP (d : ℝ) 2).eval (t ^ d)) +
         9 * (-(((d : ℝ) - 1)) * t ^ (d - 2) * fermatS d t * (u ^ 2)⁻¹) ^ 2 *
            (-(((d : ℝ) - 1)) * t ^ (d - 5) * fermatS d t * (u ^ 5)⁻¹ *
              (fermatP (d : ℝ) 3).eval (t ^ d))) =
      4 * ((d : ℝ) - 1) ^ 4 * (fermatS d t) ^ 4 * (u ^ 11)⁻¹ * t ^ (4 * d - 11) *
        (40 * ((fermatP (d : ℝ) 1).eval (t ^ d)) ^ 3 -
         45 * (fermatP (d : ℝ) 1).eval (t ^ d) * (fermatP (d : ℝ) 2).eval (t ^ d) +
         9 * (fermatP (d : ℝ) 3).eval (t ^ d)) := by
    calc 4 * (-(((d : ℝ) - 1)) * t ^ (d - 2) * fermatS d t * (u ^ 2)⁻¹) *
          (40 * (-(((d : ℝ) - 1)) * t ^ (d - 3) * fermatS d t * (u ^ 3)⁻¹ *
              (fermatP (d : ℝ) 1).eval (t ^ d)) ^ 3 -
           45 * (-(((d : ℝ) - 1)) * t ^ (d - 2) * fermatS d t * (u ^ 2)⁻¹) *
              (-(((d : ℝ) - 1)) * t ^ (d - 3) * fermatS d t * (u ^ 3)⁻¹ *
                (fermatP (d : ℝ) 1).eval (t ^ d)) *
              (-(((d : ℝ) - 1)) * t ^ (d - 4) * fermatS d t * (u ^ 4)⁻¹ *
                (fermatP (d : ℝ) 2).eval (t ^ d)) +
           9 * (-(((d : ℝ) - 1)) * t ^ (d - 2) * fermatS d t * (u ^ 2)⁻¹) ^ 2 *
              (-(((d : ℝ) - 1)) * t ^ (d - 5) * fermatS d t * (u ^ 5)⁻¹ *
                (fermatP (d : ℝ) 3).eval (t ^ d)))
        = 4 * ((d : ℝ) - 1) ^ 4 * (fermatS d t) ^ 4 *
            (40 * (t ^ (d - 2) * (t ^ (d - 3)) ^ 3) * ((u ^ 2)⁻¹ * ((u ^ 3)⁻¹) ^ 3) *
                ((fermatP (d : ℝ) 1).eval (t ^ d)) ^ 3 -
             45 * ((t ^ (d - 2)) ^ 2 * t ^ (d - 3) * t ^ (d - 4)) *
                (((u ^ 2)⁻¹) ^ 2 * (u ^ 3)⁻¹ * (u ^ 4)⁻¹) *
                (fermatP (d : ℝ) 1).eval (t ^ d) * (fermatP (d : ℝ) 2).eval (t ^ d) +
             9 * ((t ^ (d - 2)) ^ 3 * t ^ (d - 5)) * (((u ^ 2)⁻¹) ^ 3 * (u ^ 5)⁻¹) *
                (fermatP (d : ℝ) 3).eval (t ^ d)) := by ring
      _ = 4 * ((d : ℝ) - 1) ^ 4 * (fermatS d t) ^ 4 * (u ^ 11)⁻¹ * t ^ (4 * d - 11) *
            (40 * ((fermatP (d : ℝ) 1).eval (t ^ d)) ^ 3 -
             45 * (fermatP (d : ℝ) 1).eval (t ^ d) * (fermatP (d : ℝ) 2).eval (t ^ d) +
             9 * (fermatP (d : ℝ) 3).eval (t ^ d)) := by
          rw [ht_A, ht_B, ht_C, hu_A, hu_B, hu_C]; ring
  dsimp only [u] at hfactor
  rw [hfactor, fermatP_wronskian_identity]
  ring

/-- Explicit constants for `no_six_points_in_d6_box`. -/
public noncomputable def d6UpperConst (d : ℕ) : ℝ :=
  720 * (basisDerivBound d) ^ 6

public noncomputable def d6LipConst (d : ℕ) : ℝ :=
  4320 * (basisDerivBound d) ^ 6

public noncomputable def d6WronskConst (d : ℕ) : ℝ :=
  ((d : ℝ) - 1) ^ 4 * ((d : ℝ) - 2) * ((d : ℝ) + 1) * (2 * (d : ℝ) - 1) / (4 * 34560)

public lemma d6WronskConst_pos {d : ℕ} (hd : 6 ≤ d) : 0 < d6WronskConst d := by
  unfold d6WronskConst
  have hd6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : 0 < (d : ℝ) - 1 := by linarith
  have h2 : 0 < (d : ℝ) - 2 := by linarith
  have h3 : 0 < (d : ℝ) + 1 := by linarith
  have h4 : 0 < 2 * (d : ℝ) - 1 := by linarith
  positivity

private lemma wronskian_scaled_det_lower_bound {d : ℕ} (hd : 6 ≤ d) {t₀ : ℝ}
    (ht₀_pos : 0 < t₀) (ht₀_34 : t₀ ^ d ≤ 3 / 4) :
    d6WronskConst d * t₀ ^ (4 * d - 11) * |1 - 2 * t₀ ^ d| ≤
      |(Matrix.of fun (r k : Fin 6) =>
          fermatBasisDeriv d k r.1 t₀ / (r.1.factorial : ℝ)).det| := by
  let D₀ : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun r k => fermatBasisDeriv d k r.1 t₀ / (r.1.factorial : ℝ)
  let Wmat : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun r k => fermatBasisDeriv d k r.1 t₀
  have hD₀_eq : D₀ = Matrix.diagonal (fun r : Fin 6 => ((r.1.factorial : ℝ))⁻¹) * Wmat := by
    ext r k; rw [Matrix.diagonal_mul]; dsimp [D₀, Wmat]; ring
  have hprod_fac : (∏ r : Fin 6, ((r.1.factorial : ℝ))⁻¹) = (34560 : ℝ)⁻¹ := by
    simp [Fin.prod_univ_six, Nat.factorial]; norm_num
  change _ ≤ |D₀.det|
  rw [hD₀_eq, Matrix.det_mul, Matrix.det_diagonal, hprod_fac,
    det_fermatBasisDeriv_eq_wronskian hd ht₀_pos (by linarith)]
  have hd3 : 3 ≤ d := by omega
  have hf_half : (1 : ℝ) / 2 ≤ fermatS d t₀ :=
    half_le_of_eighth_le_pow hd3 (fermatS_nonneg d (by linarith))
      (by rw [fermatS_pow_d (by omega) (by linarith)]; linarith)
  have hf4_lo : ((1 : ℝ) / 16) ≤ (fermatS d t₀) ^ 4 := by
    calc ((1 : ℝ) / 16) = ((1 : ℝ) / 2) ^ 4 := by norm_num
      _ ≤ (fermatS d t₀) ^ 4 := pow_le_pow_left₀ (by norm_num) hf_half 4
  have hu_inv_lo : (1 : ℝ) ≤ ((1 - t₀ ^ d) ^ 11)⁻¹ := by
    have hu1 : (1 - t₀ ^ d) ^ 11 ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith [pow_nonneg (le_of_lt ht₀_pos) d])
    have hu_pos : 0 < (1 - t₀ ^ d) ^ 11 := pow_pos (by linarith) 11
    exact (one_le_inv₀ hu_pos).mpr hu1
  have h1_plus : (1 : ℝ) ≤ 1 + t₀ ^ d := by linarith [pow_nonneg (le_of_lt ht₀_pos) d]
  have h2_sub : (1 : ℝ) ≤ 2 - t₀ ^ d := by linarith
  have hd6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hC_pos : 0 < 4 * ((d : ℝ) - 1) ^ 4 * ((d : ℝ) - 2) * ((d : ℝ) + 1) *
      (2 * (d : ℝ) - 1) := by
    have : 0 < (d : ℝ) - 1 := by linarith
    have : 0 < (d : ℝ) - 2 := by linarith
    have : 0 < (d : ℝ) + 1 := by linarith
    have : 0 < 2 * (d : ℝ) - 1 := by linarith
    positivity
  have h4pos : 0 < (fermatS d t₀) ^ 4 := pow_pos (lt_of_lt_of_le (by norm_num) hf_half) 4
  have huinv_pos : 0 < ((1 - t₀ ^ d) ^ 11)⁻¹ := inv_pos.mpr (pow_pos (by linarith) 11)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (34560 : ℝ)⁻¹)]
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_pos hC_pos,
    abs_of_pos h4pos,
    abs_of_pos huinv_pos,
    abs_of_pos (pow_pos ht₀_pos _),
    abs_of_pos (by linarith : 0 < 1 + t₀ ^ d),
    abs_of_pos (by linarith : 0 < 2 - t₀ ^ d)]
  unfold d6WronskConst
  have hprod1 : ((1 : ℝ) / 16) * 1 * 1 * 1 ≤
      (fermatS d t₀) ^ 4 * ((1 - t₀ ^ d) ^ 11)⁻¹ * (1 + t₀ ^ d) * (2 - t₀ ^ d) := by
    refine mul_le_mul (mul_le_mul (mul_le_mul hf4_lo hu_inv_lo (by norm_num) (le_of_lt h4pos))
      h1_plus (by norm_num) (by positivity)) h2_sub (by norm_num) (by positivity)
  have hnonneg_tail : 0 ≤ t₀ ^ (4 * d - 11) * |1 - 2 * t₀ ^ d| :=
    mul_nonneg (pow_nonneg (le_of_lt ht₀_pos) _) (abs_nonneg _)
  calc ((d : ℝ) - 1) ^ 4 * ((d : ℝ) - 2) * ((d : ℝ) + 1) * (2 * (d : ℝ) - 1) /
          (4 * 34560) * t₀ ^ (4 * d - 11) * |1 - 2 * t₀ ^ d|
      = (34560 : ℝ)⁻¹ * (4 * ((d : ℝ) - 1) ^ 4 * ((d : ℝ) - 2) * ((d : ℝ) + 1) *
          (2 * (d : ℝ) - 1)) * (((1 : ℝ) / 16) * 1 * 1 * 1) *
          (t₀ ^ (4 * d - 11) * |1 - 2 * t₀ ^ d|) := by ring
    _ ≤ (34560 : ℝ)⁻¹ * (4 * ((d : ℝ) - 1) ^ 4 * ((d : ℝ) - 2) * ((d : ℝ) + 1) *
          (2 * (d : ℝ) - 1)) *
          ((fermatS d t₀) ^ 4 * ((1 - t₀ ^ d) ^ 11)⁻¹ * (1 + t₀ ^ d) * (2 - t₀ ^ d)) *
          (t₀ ^ (4 * d - 11) * |1 - 2 * t₀ ^ d|) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod1 (by positivity)) hnonneg_tail
    _ = (34560 : ℝ)⁻¹ * (4 * ((d : ℝ) - 1) ^ 4 * ((d : ℝ) - 2) * ((d : ℝ) + 1) *
          (2 * (d : ℝ) - 1) * (fermatS d t₀) ^ 4 * ((1 - t₀ ^ d) ^ 11)⁻¹ *
          t₀ ^ (4 * d - 11) * (1 + t₀ ^ d) * |1 - 2 * t₀ ^ d| * (2 - t₀ ^ d)) := by ring

private def fermatM6Int (x u v : Fin 6 → ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i k =>
    match k.1 with
    | 0 => (x i) ^ 2
    | 1 => (x i) * (u i)
    | 2 => (u i) ^ 2
    | 3 => (x i) * (v i)
    | 4 => (u i) * (v i)
    | _ => (v i) ^ 2

private lemma det_M6_int_cast (x u v : Fin 6 → ℤ) (hx_pos : ∀ i, 1 ≤ x i) :
    (((fermatM6Int x u v).det : ℤ) : ℝ) =
      (∏ i : Fin 6, ((x i : ℝ) ^ 2)) *
        (Matrix.of fun (i k : Fin 6) =>
          match k.1 with
          | 0 => (1 : ℝ)
          | 1 => (u i : ℝ) / (x i : ℝ)
          | 2 => ((u i : ℝ) / (x i : ℝ)) ^ 2
          | 3 => (v i : ℝ) / (x i : ℝ)
          | 4 => ((u i : ℝ) / (x i : ℝ)) * ((v i : ℝ) / (x i : ℝ))
          | _ => ((v i : ℝ) / (x i : ℝ)) ^ 2).det := by
  let A : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i k =>
    match k.1 with
    | 0 => (1 : ℝ)
    | 1 => (u i : ℝ) / (x i : ℝ)
    | 2 => ((u i : ℝ) / (x i : ℝ)) ^ 2
    | 3 => (v i : ℝ) / (x i : ℝ)
    | 4 => ((u i : ℝ) / (x i : ℝ)) * ((v i : ℝ) / (x i : ℝ))
    | _ => ((v i : ℝ) / (x i : ℝ)) ^ 2
  rw [int_cast_det (fermatM6Int x u v)]
  let M6_real : Matrix (Fin 6) (Fin 6) ℝ := (fermatM6Int x u v).map (fun z : ℤ => (z : ℝ))
  have hdiag : M6_real = Matrix.diagonal (fun i : Fin 6 => (x i : ℝ) ^ 2) * A := by
    ext i k
    rw [Matrix.diagonal_mul]
    have hxi_ne : (x i : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hx_pos i
      linarith
    rcases k with ⟨kv, hkv⟩
    interval_cases kv
    · change (((x i) ^ 2 : ℤ) : ℝ) = (x i : ℝ) ^ 2 * 1; push_cast; ring
    · change (((x i) * (u i) : ℤ) : ℝ) = (x i : ℝ) ^ 2 * ((u i : ℝ) / (x i : ℝ))
      push_cast; field_simp [hxi_ne]
    · change (((u i) ^ 2 : ℤ) : ℝ) = (x i : ℝ) ^ 2 * ((u i : ℝ) / (x i : ℝ)) ^ 2
      push_cast; field_simp [hxi_ne]
    · change (((x i) * (v i) : ℤ) : ℝ) = (x i : ℝ) ^ 2 * ((v i : ℝ) / (x i : ℝ))
      push_cast; field_simp [hxi_ne]
    · change (((u i) * (v i) : ℤ) : ℝ) =
        (x i : ℝ) ^ 2 * (((u i : ℝ) / (x i : ℝ)) * ((v i : ℝ) / (x i : ℝ)))
      push_cast; field_simp [hxi_ne]
    · change (((v i) ^ 2 : ℤ) : ℝ) = (x i : ℝ) ^ 2 * ((v i : ℝ) / (x i : ℝ)) ^ 2
      push_cast; field_simp [hxi_ne]
  change M6_real.det = _
  rw [hdiag, Matrix.det_mul, Matrix.det_diagonal]

set_option maxHeartbeats 400000 in
/-- **`6 × 6` Homogeneous Quadratic Determinant Box Exclusion (`D₆`):**
Cannot have 6 approximate rational points `(u_i / x_i, v_i / x_i)` to `s(t) = (1 - t^d)^{1/d}`
inside `[t₀, t₀ + δ]` (`0 < t₀`, `(t 5)^d ≤ 3 / 4`) when the Wronskian lower bound beats both the
divided-difference Lipschitz `δ`-error and the `η`-perturbation, while `X_hi¹² * (…) < 1`. -/
public theorem no_six_points_in_d6_box {d : ℕ} (hd : 6 ≤ d)
    (x u v : Fin 6 → ℤ) {X_hi t₀ δ gap η : ℝ}
    (hx_pos : ∀ i, 1 ≤ x i) (hx_hi : ∀ i, (x i : ℝ) ≤ X_hi)
    (ht₀_pos : 0 < t₀) (hδ_pos : 0 < δ) (hgap_pos : 0 < gap)
    (hη_nonneg : 0 ≤ η) (hη_half : η ≤ 1 / 2)
    (ht_lo : t₀ ≤ (u 0 : ℝ) / (x 0 : ℝ))
    (hgap : ∀ i : Fin 5,
      gap ≤ (u i.succ : ℝ) / (x i.succ : ℝ) - (u i.castSucc : ℝ) / (x i.castSucc : ℝ))
    (ht_hi : (u 5 : ℝ) / (x 5 : ℝ) ≤ t₀ + δ)
    (ht_34 : ((u 5 : ℝ) / (x 5 : ℝ)) ^ d ≤ 3 / 4)
    (herr : ∀ i : Fin 6, |(v i : ℝ) / (x i : ℝ) - fermatS d ((u i : ℝ) / (x i : ℝ))| ≤ η)
    (h_lip : d6LipConst d * δ ≤
      (1 / 2) * d6WronskConst d * t₀ ^ (4 * d - 11) * |1 - 2 * t₀ ^ d|)
    (h_pert : (17694720 : ℝ) * η <
      (1 / 2) * d6WronskConst d * t₀ ^ (4 * d - 11) * |1 - 2 * t₀ ^ d| * gap ^ 15)
    (h_upper : X_hi ^ 12 * (d6UpperConst d * δ ^ 15 + (17694720 : ℝ) * η) < 1) :
    False := by
  let t : ℕ → ℝ := fun i =>
    if h : i < 6 then (u ⟨i, h⟩ : ℝ) / (x ⟨i, h⟩ : ℝ) else 0
  let s : Fin 6 → ℝ := fun i => (v i : ℝ) / (x i : ℝ)
  have ht_eq : ∀ i : Fin 6, t i.1 = (u i : ℝ) / (x i : ℝ) := fun i => by simp [t, i.2]
  have hmono : ∀ i < 5, t i < t (i + 1) := by
    intro i hi
    let idx : Fin 5 := ⟨i, hi⟩
    have hg := hgap idx
    have h1 : t i = (u idx.castSucc : ℝ) / (x idx.castSucc : ℝ) := by
      have := ht_eq idx.castSucc; simpa [idx] using this
    have h2 : t (i + 1) = (u idx.succ : ℝ) / (x idx.succ : ℝ) := by
      have := ht_eq idx.succ; simpa [idx] using this
    linarith
  have ht_mono_le : ∀ {i j : ℕ}, i ≤ j → j ≤ 5 → t i ≤ t j := by
    intro i j hij hj5
    induction hij with
    | refl => exact le_refl _
    | @step m _ ihm => exact le_trans (ihm (by omega)) (le_of_lt (hmono m (by omega)))
  have ht_strict : ∀ {i j : ℕ}, i < j → j ≤ 5 → gap ≤ t j - t i := by
    intro i j hij hj5
    induction hij with
    | refl =>
        let idx : Fin 5 := ⟨i, by omega⟩
        have h1 : t i = (u idx.castSucc : ℝ) / (x idx.castSucc : ℝ) := by
          have := ht_eq idx.castSucc; simpa [idx] using this
        have h2 : t (i + 1) = (u idx.succ : ℝ) / (x idx.succ : ℝ) := by
          have := ht_eq idx.succ; simpa [idx] using this
        linarith [hgap idx]
    | @step m _ ihm =>
        have h1 := ihm (by omega)
        have h2 := hmono m (by omega)
        linarith
  have ht5_eq : t 5 = (u 5 : ℝ) / (x 5 : ℝ) := ht_eq 5
  have ht0_eq : t 0 = (u 0 : ℝ) / (x 0 : ℝ) := ht_eq 0
  have ht5_34 : (t 5) ^ d ≤ 3 / 4 := by rw [ht5_eq]; exact ht_34
  have ht5_le1 : t 5 ≤ 1 := by
    by_contra! hgt
    have : (1 : ℝ) < (t 5) ^ d := one_lt_pow₀ hgt (by omega)
    linarith
  have ht0_ge : t₀ ≤ t 0 := by rw [ht0_eq]; exact ht_lo
  have ht5_hi : t 5 ≤ t₀ + δ := by rw [ht5_eq]; exact ht_hi
  let ψ : Fin 6 → ℝ → ℝ := fun k y => fermatBasisDeriv d k 0 y
  let A_true : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i k => ψ k (t i.1)
  let A_pert : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i k =>
    match k.1 with
    | 0 => 1
    | 1 => t i.1
    | 2 => (t i.1) ^ 2
    | 3 => s i
    | 4 => (t i.1) * (s i)
    | _ => (s i) ^ 2
  have hpert_le : |A_pert.det - A_true.det| ≤ (17694720 : ℝ) * η := by
    have hA_b : ∀ i k : Fin 6, |A_pert i k| ≤ 4 := by
      intro i k
      have hti0 : 0 ≤ t i.1 := le_trans (le_of_lt ht₀_pos)
        (le_trans ht0_ge (ht_mono_le (Nat.zero_le _) (by omega)))
      have hti1 : t i.1 ≤ 1 := le_trans (ht_mono_le (by omega) (le_refl _)) ht5_le1
      have hti_d : (t i.1) ^ d ≤ 3 / 4 :=
        le_trans (pow_le_pow_left₀ hti0 (ht_mono_le (by omega) (le_refl _)) d) ht5_34
      have hfi0 : 0 ≤ fermatS d (t i.1) := fermatS_nonneg d (by linarith)
      have hfi1 : fermatS d (t i.1) ≤ 1 := fermatS_le_one d hti0 (by linarith)
      have hsi_err : |s i - fermatS d (t i.1)| ≤ η := by simpa [s, ht_eq i] using herr i
      have hsi_abs : |s i| ≤ 2 := by
        have := abs_add_le (fermatS d (t i.1)) (s i - fermatS d (t i.1))
        rw [add_sub_cancel, abs_of_nonneg hfi0] at this
        linarith
      fin_cases k
      · change |(1 : ℝ)| ≤ 4; norm_num
      · change |t i.1| ≤ 4; rw [abs_of_nonneg hti0]; linarith
      · change |(t i.1) ^ 2| ≤ 4; rw [abs_of_nonneg (pow_nonneg hti0 2)]
        have : (t i.1) ^ 2 ≤ 1 := pow_le_one₀ hti0 hti1; linarith
      · change |s i| ≤ 4; linarith
      · change |t i.1 * s i| ≤ 4; rw [abs_mul, abs_of_nonneg hti0]; nlinarith [abs_nonneg (s i)]
      · change |(s i) ^ 2| ≤ 4
        have : |(s i) ^ 2| = |s i| * |s i| := by rw [sq, abs_mul]
        rw [this]; nlinarith [abs_nonneg (s i)]
    have hB_b : ∀ i k : Fin 6, |A_true i k| ≤ 4 := by
      intro i k
      have hti0 : 0 ≤ t i.1 := le_trans (le_of_lt ht₀_pos)
        (le_trans ht0_ge (ht_mono_le (Nat.zero_le _) (by omega)))
      have hti1 : t i.1 ≤ 1 := le_trans (ht_mono_le (by omega) (le_refl _)) ht5_le1
      have hti_d : (t i.1) ^ d ≤ 3 / 4 :=
        le_trans (pow_le_pow_left₀ hti0 (ht_mono_le (by omega) (le_refl _)) d) ht5_34
      have hfi0 : 0 ≤ fermatS d (t i.1) := fermatS_nonneg d (by linarith)
      have hfi1 : fermatS d (t i.1) ≤ 1 := fermatS_le_one d hti0 (by linarith)
      change |fermatBasisDeriv d k 0 (t i.1)| ≤ 4
      rw [fermatBasisDeriv_zero]
      fin_cases k
      · change |(1 : ℝ)| ≤ 4; norm_num
      · change |t i.1| ≤ 4; rw [abs_of_nonneg hti0]; linarith
      · change |(t i.1) ^ 2| ≤ 4; rw [abs_of_nonneg (pow_nonneg hti0 2)]
        have : (t i.1) ^ 2 ≤ 1 := pow_le_one₀ hti0 hti1; linarith
      · change |fermatS d (t i.1)| ≤ 4; rw [abs_of_nonneg hfi0]; linarith
      · change |t i.1 * fermatS d (t i.1)| ≤ 4
        rw [abs_mul, abs_of_nonneg hti0, abs_of_nonneg hfi0]; nlinarith
      · change |(fermatS d (t i.1)) ^ 2| ≤ 4
        rw [abs_of_nonneg (sq_nonneg _)]
        have : (fermatS d (t i.1)) ^ 2 ≤ 1 := pow_le_one₀ hfi0 hfi1; linarith
    have hAB_b : ∀ i k : Fin 6, |A_pert i k - A_true i k| ≤ 4 * η := by
      intro i k
      have hti0 : 0 ≤ t i.1 := le_trans (le_of_lt ht₀_pos)
        (le_trans ht0_ge (ht_mono_le (Nat.zero_le _) (by omega)))
      have hti1 : t i.1 ≤ 1 := le_trans (ht_mono_le (by omega) (le_refl _)) ht5_le1
      have hti_d : (t i.1) ^ d ≤ 3 / 4 :=
        le_trans (pow_le_pow_left₀ hti0 (ht_mono_le (by omega) (le_refl _)) d) ht5_34
      have hfi0 : 0 ≤ fermatS d (t i.1) := fermatS_nonneg d (by linarith)
      have hfi1 : fermatS d (t i.1) ≤ 1 := fermatS_le_one d hti0 (by linarith)
      have hsi_err : |s i - fermatS d (t i.1)| ≤ η := by simpa [s, ht_eq i] using herr i
      have hsi_abs : |s i| ≤ 2 := by
        have := abs_add_le (fermatS d (t i.1)) (s i - fermatS d (t i.1))
        rw [add_sub_cancel, abs_of_nonneg hfi0] at this
        linarith
      have htrue_eq : A_true i k = fermatBasisDeriv d k 0 (t i.1) := rfl
      rw [htrue_eq, fermatBasisDeriv_zero]
      fin_cases k
      · change |(1 : ℝ) - 1| ≤ 4 * η; simp; linarith
      · change |t i.1 - t i.1| ≤ 4 * η; simp; linarith
      · change |(t i.1) ^ 2 - (t i.1) ^ 2| ≤ 4 * η; simp; linarith
      · change |s i - fermatS d (t i.1)| ≤ 4 * η; linarith
      · change |t i.1 * s i - t i.1 * fermatS d (t i.1)| ≤ 4 * η
        rw [← mul_sub, abs_mul, abs_of_nonneg hti0]
        nlinarith [abs_nonneg (s i - fermatS d (t i.1))]
      · change |(s i) ^ 2 - (fermatS d (t i.1)) ^ 2| ≤ 4 * η
        have hsq : (s i) ^ 2 - (fermatS d (t i.1)) ^ 2 =
            (s i + fermatS d (t i.1)) * (s i - fermatS d (t i.1)) := by ring
        rw [hsq, abs_mul]
        have hsum_le : |s i + fermatS d (t i.1)| ≤ 4 := by
          have := abs_add_le (s i) (fermatS d (t i.1))
          rw [abs_of_nonneg hfi0] at this
          linarith
        nlinarith [abs_nonneg (s i - fermatS d (t i.1))]
    have hdet_lip := abs_det_sub_det_le A_pert A_true (M := 4) (ε := 4 * η)
      (by norm_num) (by linarith) hA_b hB_b hAB_b
    calc |A_pert.det - A_true.det|
        ≤ ((6 : ℕ).factorial : ℝ) * (6 : ℝ) * (4 : ℝ) ^ (6 - 1) * (4 * η) := hdet_lip
      _ = (17694720 : ℝ) * η := by
          have : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num
          rw [this]; ring
  let D : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun r k => divDiffSlice (ψ k) t r.1 0
  let D₀ : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun r k => fermatBasisDeriv d k r.1 t₀ / (r.1.factorial : ℝ)
  have hA_true_fac : A_true.det =
      (∏ r : Fin 6, ∏ l ∈ Finset.range r.1, (t r.1 - t l)) * D.det :=
    det_eval_eq_prod_diff_mul_det_divDiff (n := 6) (by omega) ψ t hmono
  have hD_entries : ∀ r k : Fin 6, ∃ ξ ∈ Set.Icc t₀ (t 5),
      D r k = fermatBasisDeriv d k r.1 ξ / (r.1.factorial : ℝ) := by
    intro r k
    have hderiv_rk : ∀ j < r.1, ∀ y ∈ Set.Icc (t 0) (t r.1),
        HasDerivAt (fermatBasisDeriv d k j) (fermatBasisDeriv d k (j + 1) y) y := by
      intro j hj y hy
      apply hasDerivAt_fermatBasisDeriv hd k j (lt_trans hj r.2) y
      have hy0 : 0 ≤ y := le_trans (le_of_lt ht₀_pos) (le_trans ht0_ge hy.1)
      have hy5 : y ≤ t 5 := le_trans hy.2 (ht_mono_le (by omega) (le_refl 5))
      have hyd : y ^ d ≤ 3 / 4 := le_trans (pow_le_pow_left₀ hy0 hy5 d) ht5_34
      linarith
    obtain ⟨ξ, hξ, hdd⟩ := exists_divDiffSlice_eq_deriv_div_factorial
      (fermatBasisDeriv d k) r.1 hderiv_rk t (le_refl _) (le_refl _)
      (fun i hi => hmono i (by omega))
    exact ⟨ξ, ⟨le_trans ht0_ge hξ.1, le_trans hξ.2 (ht_mono_le (by omega) (le_refl 5))⟩, hdd⟩
  have hfac_ge1 : ∀ r : Fin 6, (1 : ℝ) ≤ (r.1.factorial : ℝ) :=
    fun r => by exact_mod_cast Nat.factorial_pos r.1
  have ht₀_le_t5 : t₀ ≤ t 5 := le_trans ht0_ge (ht_mono_le (Nat.zero_le 5) (le_refl 5))
  have ht₀_le1 : t₀ ≤ 1 := le_trans ht₀_le_t5 ht5_le1
  have ht₀_34 : t₀ ^ d ≤ 3 / 4 :=
    le_trans (pow_le_pow_left₀ (le_of_lt ht₀_pos) ht₀_le_t5 d) ht5_34
  have hD_b : ∀ r k : Fin 6, |D r k| ≤ basisDerivBound d := by
    intro r k
    obtain ⟨ξ, hξ, hEq⟩ := hD_entries r k
    rw [hEq, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one (hfac_ge1 r))]
    have hξ0 : 0 ≤ ξ := le_trans (le_of_lt ht₀_pos) hξ.1
    have hξ1 : ξ ≤ 1 := le_trans hξ.2 ht5_le1
    have hξd : ξ ^ d ≤ 3 / 4 := le_trans (pow_le_pow_left₀ hξ0 hξ.2 d) ht5_34
    exact div_le_of_le_mul₀ (by linarith [hfac_ge1 r]) (by linarith [basisDerivBound_ge_one hd])
      (le_trans (abs_fermatBasisDeriv_le hd k (by omega) hξ0 hξ1 hξd)
        (le_mul_of_one_le_right (by linarith [basisDerivBound_ge_one hd]) (hfac_ge1 r)))
  have hD₀_b : ∀ r k : Fin 6, |D₀ r k| ≤ basisDerivBound d := by
    intro r k
    dsimp [D₀]
    rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one (hfac_ge1 r))]
    exact div_le_of_le_mul₀ (by linarith [hfac_ge1 r]) (by linarith [basisDerivBound_ge_one hd])
      (le_trans (abs_fermatBasisDeriv_le hd k (by omega) (le_of_lt ht₀_pos) ht₀_le1 ht₀_34)
        (le_mul_of_one_le_right (by linarith [basisDerivBound_ge_one hd]) (hfac_ge1 r)))
  have hDD₀_b : ∀ r k : Fin 6, |D r k - D₀ r k| ≤ basisDerivBound d * δ := by
    intro r k
    obtain ⟨ξ, hξ, hEq⟩ := hD_entries r k
    dsimp [D₀]
    rw [hEq, ← sub_div, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one (hfac_ge1 r))]
    have hmvt : ‖fermatBasisDeriv d k r.1 ξ - fermatBasisDeriv d k r.1 t₀‖ ≤
        basisDerivBound d * ‖ξ - t₀‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Set.Icc t₀ (t 5)) (f' := fermatBasisDeriv d k (r.1 + 1)) ?_ ?_
        (convex_Icc t₀ (t 5)) ⟨le_refl t₀, ht₀_le_t5⟩ hξ
      · intro y hy
        have hy0 : 0 ≤ y := le_trans (le_of_lt ht₀_pos) hy.1
        have hyd : y ^ d ≤ 3 / 4 := le_trans (pow_le_pow_left₀ hy0 hy.2 d) ht5_34
        exact (hasDerivAt_fermatBasisDeriv hd k r.1 r.2 y (by linarith)).hasDerivWithinAt
      · intro y hy
        rw [Real.norm_eq_abs]
        have hy0 : 0 ≤ y := le_trans (le_of_lt ht₀_pos) hy.1
        have hy1 : y ≤ 1 := le_trans hy.2 ht5_le1
        have hyd : y ^ d ≤ 3 / 4 := le_trans (pow_le_pow_left₀ hy0 hy.2 d) ht5_34
        exact abs_fermatBasisDeriv_le hd k (by omega) hy0 hy1 hyd
    simp only [Real.norm_eq_abs] at hmvt
    have hξ_span : |ξ - t₀| ≤ δ := by
      rw [abs_of_nonneg (by linarith [hξ.1])]
      linarith [hξ.2, ht5_hi]
    have hnum_le : |fermatBasisDeriv d k r.1 ξ - fermatBasisDeriv d k r.1 t₀| ≤
        basisDerivBound d * δ :=
      le_trans hmvt (mul_le_mul_of_nonneg_left hξ_span (by linarith [basisDerivBound_ge_one hd]))
    exact div_le_of_le_mul₀ (by linarith [hfac_ge1 r])
      (mul_nonneg (by linarith [basisDerivBound_ge_one hd]) (le_of_lt hδ_pos))
      (le_trans hnum_le (le_mul_of_one_le_right
        (mul_nonneg (by linarith [basisDerivBound_ge_one hd]) (le_of_lt hδ_pos)) (hfac_ge1 r)))
  have hD_det_hi : |D.det| ≤ d6UpperConst d := by
    have h := abs_det_le_factorial_mul_pow D
      (le_trans zero_le_one (basisDerivBound_ge_one hd)) hD_b
    unfold d6UpperConst
    have h6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num
    rwa [h6] at h
  have hD_sub_D₀ : |D.det - D₀.det| ≤ d6LipConst d * δ := by
    have h := abs_det_sub_det_le D D₀ (M := basisDerivBound d) (ε := basisDerivBound d * δ)
      (basisDerivBound_ge_one hd)
      (mul_nonneg (by linarith [basisDerivBound_ge_one hd]) (le_of_lt hδ_pos))
      hD_b hD₀_b hDD₀_b
    unfold d6LipConst
    have h6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num
    calc |D.det - D₀.det|
        ≤ ((6 : ℕ).factorial : ℝ) * (6 : ℝ) * (basisDerivBound d) ^ (6 - 1) *
            (basisDerivBound d * δ) := h
      _ = 4320 * (basisDerivBound d) ^ 6 * δ := by rw [h6]; ring
  have hD₀_lo : d6WronskConst d * t₀ ^ (4 * d - 11) * |1 - 2 * t₀ ^ d| ≤ |D₀.det| :=
    wronskian_scaled_det_lower_bound hd ht₀_pos ht₀_34
  have hD_lo : (1 / 2) * d6WronskConst d * t₀ ^ (4 * d - 11) * |1 - 2 * t₀ ^ d| ≤ |D.det| := by
    have htri : |D₀.det| - |D.det - D₀.det| ≤ |D.det| := by
      have := abs_add_le D.det (D₀.det - D.det)
      have hsub : D.det + (D₀.det - D.det) = D₀.det := by ring
      rw [hsub, abs_sub_comm] at this
      linarith
    linarith
  let V_prod : ℝ := ∏ r : Fin 6, ∏ l ∈ Finset.range r.1, (t r.1 - t l)
  have hV_nonneg : 0 ≤ V_prod := by
    refine Finset.prod_nonneg (fun r _ => Finset.prod_nonneg ?_)
    intro l hl
    rw [Finset.mem_range] at hl
    have := ht_strict hl (by omega)
    linarith
  have hV_lo : gap ^ 15 ≤ V_prod := by
    have h_inner : ∀ r : Fin 6, gap ^ r.1 ≤ ∏ l ∈ Finset.range r.1, (t r.1 - t l) := by
      intro r
      have hr5 : r.1 ≤ 5 := by omega
      calc gap ^ r.1 = ∏ _l ∈ Finset.range r.1, gap := by simp
        _ ≤ ∏ l ∈ Finset.range r.1, (t r.1 - t l) :=
            finset_prod_nonneg_le _ _ _ (fun _ _ => le_of_lt hgap_pos)
              (fun l hl => ht_strict (Finset.mem_range.mp hl) hr5)
    calc gap ^ 15 = ∏ r : Fin 6, gap ^ r.1 := by simp [Fin.prod_univ_six]; ring
      _ ≤ ∏ r : Fin 6, ∏ l ∈ Finset.range r.1, (t r.1 - t l) :=
          finset_prod_nonneg_le _ _ _ (fun _ _ => by positivity) (fun r _ => h_inner r)
  have hV_hi : V_prod ≤ δ ^ 15 := by
    have h_inner : ∀ r : Fin 6, (∏ l ∈ Finset.range r.1, (t r.1 - t l)) ≤ δ ^ r.1 := by
      intro r
      have hr5 : r.1 ≤ 5 := by omega
      calc ∏ l ∈ Finset.range r.1, (t r.1 - t l)
          ≤ ∏ _l ∈ Finset.range r.1, δ :=
            finset_prod_nonneg_le _ _ _
              (fun l hl => by
                have := ht_strict (Finset.mem_range.mp hl) hr5; linarith)
              (fun l hl => by
                rw [Finset.mem_range] at hl
                have htl : t₀ ≤ t l := le_trans ht0_ge (ht_mono_le (Nat.zero_le l) (by omega))
                have htr : t r.1 ≤ t₀ + δ := le_trans (ht_mono_le hr5 (le_refl 5)) ht5_hi
                linarith)
        _ = δ ^ r.1 := by simp
    calc (∏ r : Fin 6, ∏ l ∈ Finset.range r.1, (t r.1 - t l))
        ≤ ∏ r : Fin 6, δ ^ r.1 :=
          finset_prod_nonneg_le _ _ _
            (fun r _ => Finset.prod_nonneg (fun l hl => by
              have hr5 : r.1 ≤ 5 := by omega
              have := ht_strict (Finset.mem_range.mp hl) hr5; linarith))
            (fun r _ => h_inner r)
      _ = δ ^ 15 := by simp [Fin.prod_univ_six]; ring
  have hA_true_lo :
      (1 / 2) * d6WronskConst d * t₀ ^ (4 * d - 11) * |1 - 2 * t₀ ^ d| * gap ^ 15 ≤
      |A_true.det| := by
    rw [hA_true_fac, abs_mul, abs_of_nonneg hV_nonneg]
    calc (1 / 2) * d6WronskConst d * t₀ ^ (4 * d - 11) * |1 - 2 * t₀ ^ d| * gap ^ 15
        = gap ^ 15 * ((1 / 2) * d6WronskConst d * t₀ ^ (4 * d - 11) * |1 - 2 * t₀ ^ d|) := by ring
      _ ≤ V_prod * |D.det| := mul_le_mul hV_lo hD_lo
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (d6WronskConst_pos hd)))
            (pow_nonneg (le_of_lt ht₀_pos) _)) (abs_nonneg _)) hV_nonneg
  have hA_pert_pos : 0 < |A_pert.det| := by
    have htri : |A_true.det| - |A_pert.det - A_true.det| ≤ |A_pert.det| := by
      have := abs_add_le A_pert.det (A_true.det - A_pert.det)
      have hsub : A_pert.det + (A_true.det - A_pert.det) = A_true.det := by ring
      rw [hsub, abs_sub_comm] at this
      linarith
    linarith
  have hA_true_hi : |A_true.det| ≤ d6UpperConst d * δ ^ 15 := by
    rw [hA_true_fac, abs_mul, abs_of_nonneg hV_nonneg]
    have hC0 : 0 ≤ d6UpperConst d := by
      unfold d6UpperConst
      have := basisDerivBound_ge_one hd
      positivity
    calc V_prod * |D.det|
        ≤ δ ^ 15 * d6UpperConst d := mul_le_mul hV_hi hD_det_hi (abs_nonneg _) (by positivity)
      _ = d6UpperConst d * δ ^ 15 := by ring
  have hA_pert_hi : |A_pert.det| ≤ d6UpperConst d * δ ^ 15 + (17694720 : ℝ) * η := by
    have htri : |A_pert.det| ≤ |A_true.det| + |A_pert.det - A_true.det| := by
      calc |A_pert.det| = |A_true.det + (A_pert.det - A_true.det)| := by ring_nf
        _ ≤ |A_true.det| + |A_pert.det - A_true.det| := abs_add_le _ _
    linarith
  have hA_pert_eq : A_pert = Matrix.of fun (i k : Fin 6) =>
      match k.1 with
      | 0 => (1 : ℝ)
      | 1 => (u i : ℝ) / (x i : ℝ)
      | 2 => ((u i : ℝ) / (x i : ℝ)) ^ 2
      | 3 => (v i : ℝ) / (x i : ℝ)
      | 4 => ((u i : ℝ) / (x i : ℝ)) * ((v i : ℝ) / (x i : ℝ))
      | _ => ((v i : ℝ) / (x i : ℝ)) ^ 2 := by
    ext i k
    dsimp [A_pert, s]
    rw [ht_eq i]
  obtain ⟨d6_int, hd6_cast⟩ : ∃ d6_int : ℤ,
      (d6_int : ℝ) = (∏ i : Fin 6, ((x i : ℝ) ^ 2)) * A_pert.det :=
    ⟨(fermatM6Int x u v).det, by rw [hA_pert_eq]; exact det_M6_int_cast x u v hx_pos⟩
  have hx2_prod_pos : 0 < ∏ i : Fin 6, ((x i : ℝ) ^ 2) := by
    refine Finset.prod_pos ?_
    intro i _
    have : (1 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hx_pos i
    positivity
  have hx2_prod_hi : (∏ i : Fin 6, ((x i : ℝ) ^ 2)) ≤ X_hi ^ 12 := by
    have hX1 : (1 : ℝ) ≤ X_hi := le_trans (by exact_mod_cast hx_pos 0) (hx_hi 0)
    have h := finset_prod_abs_le_pow Finset.univ (fun i : Fin 6 => (x i : ℝ) ^ 2) (B := X_hi ^ 2)
      (by positivity) ?_
    · rw [abs_of_pos hx2_prod_pos, Finset.card_univ, Fintype.card_fin] at h
      calc (∏ i : Fin 6, ((x i : ℝ) ^ 2)) ≤ (X_hi ^ 2) ^ 6 := h
        _ = X_hi ^ 12 := by ring
    · intro i _
      rw [abs_of_nonneg (sq_nonneg _)]
      have hxi0 : 0 ≤ (x i : ℝ) := le_trans zero_le_one (by exact_mod_cast hx_pos i)
      exact pow_le_pow_left₀ hxi0 (hx_hi i) 2
  have hM6_pos : 0 < |(d6_int : ℝ)| := by
    rw [hd6_cast, abs_mul, abs_of_pos hx2_prod_pos]
    exact mul_pos hx2_prod_pos hA_pert_pos
  have hM6_lt1 : |(d6_int : ℝ)| < 1 := by
    have hX1 : (1 : ℝ) ≤ X_hi := le_trans (by exact_mod_cast hx_pos 0) (hx_hi 0)
    rw [hd6_cast, abs_mul, abs_of_pos hx2_prod_pos]
    calc (∏ i : Fin 6, ((x i : ℝ) ^ 2)) * |A_pert.det|
        ≤ X_hi ^ 12 * (d6UpperConst d * δ ^ 15 + (17694720 : ℝ) * η) :=
          mul_le_mul hx2_prod_hi hA_pert_hi (abs_nonneg _) (by positivity)
      _ < 1 := h_upper
  have hne0 : d6_int ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, abs_zero] at hM6_pos
    exact lt_irrefl 0 hM6_pos
  have hge1 : (1 : ℝ) ≤ |(d6_int : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne0
  linarith

end Erdos477Proofs

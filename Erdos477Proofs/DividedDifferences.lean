/-
Copyright 2026 The Formal Conjectures Authors, Tyler Wildberger, and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Newton Divided Differences, Iterated Rolle Mean-Value Formula, and Vandermonde Factorization

Provides a unified 1D calculus and determinant engine for both `3 × 3` (`D₃`) and `6 × 6` (`D₆`)
determinant bounds:
1. `newtonInterpPoly_eval`: Aitken–Neville polynomial proof of Newton's divided-difference
   interpolation formula at `k + 1` distinct nodes.
2. `exists_divDiffSlice_eq_deriv_div_factorial`: `k`-fold iterated Rolle's theorem proving
   `f[t₀, …, t_k] = f^{(k)}(ξ) / k!` for an explicit `HasDerivAt` chain `F : ℕ → ℝ → ℝ`.
3. `det_eval_eq_prod_diff_mul_det_divDiff`: `M = L * D` lower-triangular Newton basis matrix
   factorization `det [ψ_k(t_i)] = (∏_{r} ∏_{l < r} (t_r - t_l)) * det [ψ_k[t₀, …, t_r]]`.
-/

@[expose] public section

open Polynomial Matrix

namespace Erdos477Proofs

/-- Contiguous divided difference `f[t_a, t_{a+1}, …, t_{a+k}]` of order `k` starting at `a`. -/
public noncomputable def divDiffSlice (f : ℝ → ℝ) (t : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, a => f (t a)
  | k + 1, a => (divDiffSlice f t k (a + 1) - divDiffSlice f t k a) / (t (a + k + 1) - t a)

/-- Newton basis polynomial `∏_{l=0}^{r-1} (X - t_{a+l})` in `ℝ[X]`. -/
public noncomputable def newtonBasisPoly (t : ℕ → ℝ) (a : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | r + 1 => newtonBasisPoly t a r * (X - C (t (a + r)))

public lemma newtonBasisPoly_eval (t : ℕ → ℝ) (a r : ℕ) (x : ℝ) :
    (newtonBasisPoly t a r).eval x = ∏ l ∈ Finset.range r, (x - t (a + l)) := by
  induction r with
  | zero => simp [newtonBasisPoly]
  | succ r ih =>
      simp [newtonBasisPoly, Finset.prod_range_succ, ih]

public lemma newtonBasisPoly_eval_zero_of_lt (t : ℕ → ℝ) (a r i : ℕ) (hi : i < r) :
    (newtonBasisPoly t a r).eval (t (a + i)) = 0 := by
  rw [newtonBasisPoly_eval]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hi) ?_
  ring

private lemma newtonBasisPoly_monic (t : ℕ → ℝ) (a r : ℕ) :
    (newtonBasisPoly t a r).Monic := by
  induction r with
  | zero =>
      rw [newtonBasisPoly]
      exact Polynomial.monic_one
  | succ r ih =>
      rw [newtonBasisPoly]
      exact ih.mul (Polynomial.monic_X_sub_C _)

private lemma newtonBasisPoly_natDegree (t : ℕ → ℝ) (a r : ℕ) :
    (newtonBasisPoly t a r).natDegree = r := by
  induction r with
  | zero => simp [newtonBasisPoly]
  | succ r ih =>
      rw [newtonBasisPoly,
        Polynomial.natDegree_mul (newtonBasisPoly_monic t a r).ne_zero (X_sub_C_ne_zero _),
        ih, Polynomial.natDegree_X_sub_C]

private lemma newtonBasisPoly_coeff_self (t : ℕ → ℝ) (a r : ℕ) :
    (newtonBasisPoly t a r).coeff r = 1 := by
  have h := (newtonBasisPoly_monic t a r).leadingCoeff
  rwa [Polynomial.leadingCoeff, newtonBasisPoly_natDegree] at h

private lemma newtonBasisPoly_coeff_gt (t : ℕ → ℝ) (a r j : ℕ) (hj : r < j) :
    (newtonBasisPoly t a r).coeff j = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [newtonBasisPoly_natDegree]
  exact hj

/-- Newton interpolating polynomial of degree `≤ k` at nodes `t_a, …, t_{a+k}`. -/
public noncomputable def newtonInterpPoly (f : ℝ → ℝ) (t : ℕ → ℝ) (k a : ℕ) : ℝ[X] :=
  ∑ r ∈ Finset.range (k + 1), C (divDiffSlice f t r a) * newtonBasisPoly t a r

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ[X]) (j : ℕ) :
    (∑ r ∈ s, g r).coeff j = ∑ r ∈ s, (g r).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Polynomial.coeff_add, ih]

private lemma eval_finset_sum_aux {ι : Type*} (s : Finset ι) (g : ι → ℝ[X]) (x : ℝ) :
    (∑ r ∈ s, g r).eval x = ∑ r ∈ s, (g r).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma newtonInterpPoly_coeff_gt (f : ℝ → ℝ) (t : ℕ → ℝ) (k a j : ℕ) (hj : k < j) :
    (newtonInterpPoly f t k a).coeff j = 0 := by
  unfold newtonInterpPoly
  rw [coeff_finset_sum]
  refine Finset.sum_eq_zero ?_
  intro r hr
  rw [Finset.mem_range] at hr
  rw [Polynomial.coeff_C_mul, newtonBasisPoly_coeff_gt t a r j (by omega), mul_zero]

private lemma newtonInterpPoly_natDegree_le (f : ℝ → ℝ) (t : ℕ → ℝ) (k a : ℕ) :
    (newtonInterpPoly f t k a).natDegree ≤ k := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  exact newtonInterpPoly_coeff_gt f t k a j hj

private lemma newtonInterpPoly_coeff_top (f : ℝ → ℝ) (t : ℕ → ℝ) (k a : ℕ) :
    (newtonInterpPoly f t k a).coeff k = divDiffSlice f t k a := by
  unfold newtonInterpPoly
  rw [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    newtonBasisPoly_coeff_self, mul_one, coeff_finset_sum]
  have hzero : ∑ x ∈ Finset.range k, (C (divDiffSlice f t x a) * newtonBasisPoly t a x).coeff k = 0 := by
    refine Finset.sum_eq_zero ?_
    intro r hr
    rw [Finset.mem_range] at hr
    rw [Polynomial.coeff_C_mul, newtonBasisPoly_coeff_gt t a r k hr, mul_zero]
  rw [hzero, zero_add]

private lemma coeff_X_sub_C_mul_top {P : ℝ[X]} (c : ℝ) (k : ℕ) (hdeg : P.natDegree ≤ k) :
    ((X - C c) * P).coeff (k + 1) = P.coeff k := by
  have h0 : P.coeff (k + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [sub_mul, Polynomial.coeff_sub, mul_comm X P, Polynomial.coeff_mul_X,
    Polynomial.coeff_C_mul, h0, mul_zero, sub_zero]

/-- **Newton's Divided-Difference Interpolation Theorem:**
If `t_a, …, t_{a+k}` are pairwise distinct, `newtonInterpPoly f t k a` evaluates to `f(t_{a+i})`
at every `0 ≤ i ≤ k`. -/
public theorem newtonInterpPoly_eval (f : ℝ → ℝ) (t : ℕ → ℝ) (k : ℕ) :
    ∀ (a : ℕ), (∀ i ≤ k, ∀ j ≤ k, t (a + i) = t (a + j) → i = j) →
      ∀ i ≤ k, (newtonInterpPoly f t k a).eval (t (a + i)) = f (t (a + i)) := by
  induction k with
  | zero =>
      intro a _ i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp [newtonInterpPoly, newtonBasisPoly, divDiffSlice]
  | succ k ih =>
      intro a hinj
      have hinj0 : ∀ i ≤ k, ∀ j ≤ k, t (a + i) = t (a + j) → i = j :=
        fun i hi j hj h => hinj i (by omega) j (by omega) h
      have hinj1 : ∀ i ≤ k, ∀ j ≤ k, t (a + 1 + i) = t (a + 1 + j) → i = j := by
        intro i hi j hj h
        have h' : t (a + (i + 1)) = t (a + (j + 1)) := by
          simpa [Nat.add_assoc, Nat.add_comm 1] using h
        have heq := hinj (i + 1) (by omega) (j + 1) (by omega) h'
        omega
      have ih0 := ih a hinj0
      have ih1 := ih (a + 1) hinj1
      let P₀ : ℝ[X] := newtonInterpPoly f t k a
      let P₁ : ℝ[X] := newtonInterpPoly f t k (a + 1)
      have hne_end : t (a + k + 1) - t a ≠ 0 := by
        intro hsub
        have heq : t (a + (k + 1)) = t (a + 0) := by
          have : t (a + k + 1) = t a := sub_eq_zero.mp hsub
          simpa [Nat.add_assoc] using this
        have := hinj (k + 1) (le_refl _) 0 (by omega) heq
        omega
      let Q : ℝ[X] :=
        C ((t (a + k + 1) - t a)⁻¹) * ((X - C (t a)) * P₁ - (X - C (t (a + k + 1))) * P₀)
      have hQ_eval : ∀ i ≤ k + 1, Q.eval (t (a + i)) = f (t (a + i)) := by
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          simp only [Q, Nat.add_zero, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul, zero_sub]
          have hP₀ : P₀.eval (t a) = f (t a) := by simpa using ih0 0 (Nat.zero_le _)
          rw [hP₀]
          have hne' : t a - t (a + k + 1) ≠ 0 := by
            intro h; exact hne_end (by linarith)
          field_simp [hne_end]
          ring
        · by_cases hik : i = k + 1
          · subst hik
            have hta : a + (k + 1) = a + k + 1 := by omega
            have hP₁ : P₁.eval (t (a + k + 1)) = f (t (a + k + 1)) := by
              have := ih1 k (le_refl k)
              simpa [P₁, Nat.add_assoc, Nat.add_comm 1 k] using this
            simp only [Q, hta, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul, sub_zero, hP₁]
            field_simp [hne_end]
          · have hik_le : i ≤ k := by omega
            have him1 : i - 1 ≤ k := by omega
            have hP₀ : P₀.eval (t (a + i)) = f (t (a + i)) := ih0 i hik_le
            have hP₁ : P₁.eval (t (a + i)) = f (t (a + i)) := by
              have := ih1 (i - 1) him1
              have hidx : a + 1 + (i - 1) = a + i := by omega
              rwa [hidx] at this
            simp only [Q, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_sub, Polynomial.eval_X, hP₀, hP₁]
            field_simp [hne_end]
            ring
      let P_next : ℝ[X] := newtonInterpPoly f t (k + 1) a
      let R : ℝ[X] := Q - P_next
      have hR_deg : R.natDegree ≤ k := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro j hj
        by_cases hjk : j = k + 1
        · subst hjk
          have hQc : Q.coeff (k + 1) = divDiffSlice f t (k + 1) a := by
            simp only [Q, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
              coeff_X_sub_C_mul_top (t a) k (newtonInterpPoly_natDegree_le f t k (a + 1)),
              coeff_X_sub_C_mul_top (t (a + k + 1)) k (newtonInterpPoly_natDegree_le f t k a),
              P₁, P₀, newtonInterpPoly_coeff_top, divDiffSlice]
            ring
          simp only [R, P_next, Polynomial.coeff_sub, hQc, newtonInterpPoly_coeff_top, sub_self]
        · have hj_gt : k + 1 < j := by omega
          have hQ0 : Q.coeff j = 0 := by
            have hd1 : ((X - C (t a)) * P₁).natDegree ≤ k + 1 := by
              calc ((X - C (t a)) * P₁).natDegree
                  ≤ (X - C (t a)).natDegree + P₁.natDegree := Polynomial.natDegree_mul_le
                _ ≤ 1 + k := Nat.add_le_add (by rw [Polynomial.natDegree_X_sub_C])
                    (newtonInterpPoly_natDegree_le f t k (a + 1))
                _ = k + 1 := Nat.add_comm 1 k
            have hd2 : ((X - C (t (a + k + 1))) * P₀).natDegree ≤ k + 1 := by
              calc ((X - C (t (a + k + 1))) * P₀).natDegree
                  ≤ (X - C (t (a + k + 1))).natDegree + P₀.natDegree := Polynomial.natDegree_mul_le
                _ ≤ 1 + k := Nat.add_le_add (by rw [Polynomial.natDegree_X_sub_C])
                    (newtonInterpPoly_natDegree_le f t k a)
                _ = k + 1 := Nat.add_comm 1 k
            simp only [Q, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd1 hj_gt),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd2 hj_gt),
              sub_self, mul_zero]
          simp only [R, P_next, Polynomial.coeff_sub, hQ0,
            newtonInterpPoly_coeff_gt f t (k + 1) a j hj_gt, sub_self]
      have hR_roots : ∀ i ≤ k, R.eval (t (a + i)) = 0 := by
        intro i hi
        have hPn : P_next.eval (t (a + i)) = P₀.eval (t (a + i)) := by
          dsimp [P_next, P₀, newtonInterpPoly]
          rw [Finset.sum_range_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            newtonBasisPoly_eval_zero_of_lt t a (k + 1) i (by omega), mul_zero, add_zero]
        rw [Polynomial.eval_sub, hQ_eval i (by omega), hPn, ih0 i hi, sub_self]
      have hR_zero : R = 0 := by
        by_contra hR_ne
        let Z : Finset ℝ := (Finset.range (k + 1)).image (fun i => t (a + i))
        have hZ_card : Z.card = k + 1 := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro i hi j hj hij
          rw [Finset.mem_coe, Finset.mem_range] at hi hj
          exact hinj0 i (by omega) j (by omega) hij
        have hZ_sub : Z.val ⊆ R.roots := by
          rw [Multiset.subset_iff]
          intro z hz
          have hz' : z ∈ Z := hz
          rcases Finset.mem_image.mp hz' with ⟨i, hi, rfl⟩
          rw [Finset.mem_range] at hi
          rw [Polynomial.mem_roots hR_ne]
          exact hR_roots i (by omega)
        have hcard_le := Polynomial.card_le_degree_of_subset_roots hZ_sub
        omega
      have hQP : P_next = Q := (sub_eq_zero.mp hR_zero).symm
      intro i hi
      rw [show newtonInterpPoly f t (k + 1) a = P_next from rfl, hQP]
      exact hQ_eval i hi

/-- `m`-fold iterated Rolle's theorem on an explicit derivative chain `G : ℕ → ℝ → ℝ`. -/
public theorem iterated_rolle_hasDerivAt {a b : ℝ} (G : ℕ → ℝ → ℝ) (m : ℕ)
    (hderiv : ∀ j < m, ∀ x ∈ Set.Icc a b, HasDerivAt (G j) (G (j + 1) x) x) :
    ∀ (t : ℕ → ℝ), a ≤ t 0 → t m ≤ b → (∀ i < m, t i < t (i + 1)) →
      (∀ i ≤ m, G 0 (t i) = 0) →
      ∃ ξ ∈ Set.Icc a b, G m ξ = 0 := by
  induction m generalizing G with
  | zero =>
      intro t ha hb _ hzero
      exact ⟨t 0, ⟨ha, hb⟩, hzero 0 (le_refl 0)⟩
  | succ m ih =>
      intro t ha hb hmono hzero
      have ht_le : ∀ {i j : ℕ}, i ≤ j → j ≤ m + 1 → t i ≤ t j := by
        intro i j hij hjm
        induction hij with
        | refl => exact le_refl _
        | @step r _ ihr =>
            exact le_trans (ihr (by omega)) (le_of_lt (hmono r (by omega)))
      have hex_step : ∀ i ≤ m, ∃ c ∈ Set.Ioo (t i) (t (i + 1)), G 1 c = 0 := by
        intro i hi
        have hti_lt : t i < t (i + 1) := hmono i (by omega)
        have hsub : Set.Icc (t i) (t (i + 1)) ⊆ Set.Icc a b := by
          intro x hx
          have hlo : a ≤ t i := le_trans ha (ht_le (Nat.zero_le i) (by omega))
          have hhi : t (i + 1) ≤ b := le_trans (ht_le (by omega) (le_refl _)) hb
          exact ⟨le_trans hlo hx.1, le_trans hx.2 hhi⟩
        have hcont : ContinuousOn (G 0) (Set.Icc (t i) (t (i + 1))) := by
          intro x hx
          exact (hderiv 0 (by omega) x (hsub hx)).continuousAt.continuousWithinAt
        have heq0 : G 0 (t i) = G 0 (t (i + 1)) := by
          rw [hzero i (by omega), hzero (i + 1) (by omega)]
        exact exists_hasDerivAt_eq_zero hti_lt hcont heq0
          (fun x hx => hderiv 0 (by omega) x (hsub ⟨le_of_lt hx.1, le_of_lt hx.2⟩))
      let t' : ℕ → ℝ := fun i =>
        if hi : i ≤ m then Classical.choose (hex_step i hi) else t (m + 1)
      have ht'_spec : ∀ i (hi : i ≤ m),
          t' i ∈ Set.Ioo (t i) (t (i + 1)) ∧ G 1 (t' i) = 0 := by
        intro i hi
        simp only [t', hi, ↓reduceDIte]
        exact Classical.choose_spec (hex_step i hi)
      have ha' : a ≤ t' 0 := by
        have h0 := (ht'_spec 0 (Nat.zero_le m)).1.1
        linarith
      have hb' : t' m ≤ b := by
        have hm := (ht'_spec m (le_refl m)).1.2
        linarith
      have hmono' : ∀ i < m, t' i < t' (i + 1) := by
        intro i hi
        have h1 := (ht'_spec i (by omega)).1.2
        have h2 := (ht'_spec (i + 1) (by omega)).1.1
        linarith
      have hzero' : ∀ i ≤ m, G 1 (t' i) = 0 :=
        fun i hi => (ht'_spec i hi).2
      have hderiv' : ∀ j < m, ∀ x ∈ Set.Icc a b, HasDerivAt (G (j + 1)) (G (j + 2) x) x :=
        fun j hj x hx => hderiv (j + 1) (by omega) x hx
      exact ih (fun j => G (j + 1)) hderiv' t' ha' hb' hmono' hzero'

private lemma iterate_derivative_eq_C_factorial_mul_coeff (P : ℝ[X]) :
    ∀ m : ℕ, P.natDegree ≤ m →
      (Polynomial.derivative^[m] P) = C ((m.factorial : ℝ) * P.coeff m) := by
  intro m
  induction m generalizing P with
  | zero =>
      intro hdeg
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)]
      simp
  | succ m ih =>
      intro hdeg
      rw [Function.iterate_succ_apply]
      have hdeg' : (Polynomial.derivative P).natDegree ≤ m := by
        calc (Polynomial.derivative P).natDegree ≤ P.natDegree - 1 :=
              Polynomial.natDegree_derivative_le P
          _ ≤ m := by omega
      rw [ih (Polynomial.derivative P) hdeg', Polynomial.coeff_derivative]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      ring

/-- **Mean-Value Theorem for Divided Differences:**
Given an explicit derivative sequence `F : ℕ → ℝ → ℝ` on `[a, b]` (`F 0 = f`) and strictly
increasing points `a ≤ t 0 < t 1 < … < t m ≤ b`, there exists `ξ ∈ [a, b]` such that
`divDiffSlice (F 0) t m 0 = F m ξ / m!`. -/
public theorem exists_divDiffSlice_eq_deriv_div_factorial {a b : ℝ} (F : ℕ → ℝ → ℝ) (m : ℕ)
    (hderiv : ∀ j < m, ∀ x ∈ Set.Icc a b, HasDerivAt (F j) (F (j + 1) x) x)
    (t : ℕ → ℝ) (ha : a ≤ t 0) (hb : t m ≤ b) (hmono : ∀ i < m, t i < t (i + 1)) :
    ∃ ξ ∈ Set.Icc a b, divDiffSlice (F 0) t m 0 = F m ξ / (m.factorial : ℝ) := by
  have ht_strict : ∀ i j, i < j → j ≤ m → t i < t j := by
    intro i j hij hjm
    induction hij with
    | refl => exact hmono i (by omega)
    | @step r _ ihr => exact lt_trans (ihr (by omega)) (hmono r (by omega))
  have hinj : ∀ i ≤ m, ∀ j ≤ m, t (0 + i) = t (0 + j) → i = j := by
    intro i hi j hj heq
    simp only [Nat.zero_add] at heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (ht_strict i j hlt hj))
    · rfl
    · exact absurd heq.symm (ne_of_lt (ht_strict j i hgt hi))
  let P : ℝ[X] := newtonInterpPoly (F 0) t m 0
  let G : ℕ → ℝ → ℝ := fun j x => F j x - (Polynomial.derivative^[j] P).eval x
  have hG_deriv : ∀ j < m, ∀ x ∈ Set.Icc a b, HasDerivAt (G j) (G (j + 1) x) x := by
    intro j hj x hx
    show HasDerivAt (fun x => F j x - ((Polynomial.derivative^[j] P).eval x))
      (F (j + 1) x - ((Polynomial.derivative^[j + 1] P).eval x)) x
    rw [Function.iterate_succ_apply' Polynomial.derivative j P]
    exact (hderiv j hj x hx).sub ((Polynomial.derivative^[j] P).hasDerivAt x)
  have hG_zero : ∀ i ≤ m, G 0 (t i) = 0 := by
    intro i hi
    dsimp [G, P]
    have hev := newtonInterpPoly_eval (F 0) t m 0 hinj i hi
    simp only [Nat.zero_add] at hev
    rw [hev, sub_self]
  obtain ⟨ξ, hξ, hGm⟩ := iterated_rolle_hasDerivAt G m hG_deriv t ha hb hmono hG_zero
  refine ⟨ξ, hξ, ?_⟩
  dsimp [G] at hGm
  rw [iterate_derivative_eq_C_factorial_mul_coeff P m (newtonInterpPoly_natDegree_le (F 0) t m 0),
    Polynomial.eval_C] at hGm
  have htop : P.coeff m = divDiffSlice (F 0) t m 0 := newtonInterpPoly_coeff_top (F 0) t m 0
  rw [htop] at hGm
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have heq : F m ξ = (m.factorial : ℝ) * divDiffSlice (F 0) t m 0 := sub_eq_zero.mp hGm
  rw [heq, mul_div_cancel_left₀ _ hfac]

/-- **Vandermonde–Divided-Difference Matrix Determinant Factorization:**
For any `n ≥ 1`, any `n` functions `ψ : Fin n → ℝ → ℝ`, and any strictly increasing sequence
`t : ℕ → ℝ` on `0, …, n - 1`,
`det (fun i k => ψ k (t i)) = (∏ r : Fin n, ∏ l ∈ range r, (t r - t l)) * det (fun r k => divDiffSlice (ψ k) t r 0)`. -/
public theorem det_eval_eq_prod_diff_mul_det_divDiff {n : ℕ} (hn : 1 ≤ n)
    (ψ : Fin n → ℝ → ℝ) (t : ℕ → ℝ) (hmono : ∀ i < n - 1, t i < t (i + 1)) :
    (Matrix.of fun (i k : Fin n) => ψ k (t i.1)).det =
      (∏ r : Fin n, ∏ l ∈ Finset.range r.1, (t r.1 - t l)) *
        (Matrix.of fun (r k : Fin n) => divDiffSlice (ψ k) t r.1 0).det := by
  have ht_strict : ∀ i j, i < j → j ≤ n - 1 → t i < t j := by
    intro i j hij hjn
    induction hij with
    | refl => exact hmono i (by omega)
    | @step r _ ihr => exact lt_trans (ihr (by omega)) (hmono r (by omega))
  have hinj : ∀ i ≤ n - 1, ∀ j ≤ n - 1, t (0 + i) = t (0 + j) → i = j := by
    intro i hi j hj heq
    simp only [Nat.zero_add] at heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (ht_strict i j hlt hj))
    · rfl
    · exact absurd heq.symm (ne_of_lt (ht_strict j i hgt hi))
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i r => (newtonBasisPoly t 0 r.1).eval (t i.1)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r k => divDiffSlice (ψ k) t r.1 0
  have hmul : (Matrix.of fun (i k : Fin n) => ψ k (t i.1)) = L * D := by
    ext i k
    simp only [Matrix.of_apply, Matrix.mul_apply, L, D]
    have hev := newtonInterpPoly_eval (ψ k) t (n - 1) 0 hinj i.1 (by omega)
    simp only [Nat.zero_add] at hev
    rw [← hev]
    dsimp only [newtonInterpPoly]
    rw [eval_finset_sum_aux]
    have hrange : n - 1 + 1 = n := by omega
    rw [hrange, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl ?_
    intro r _
    simp [mul_comm]
  have hL_tri : L.IsLowerTriangular := by
    intro i r hir
    have hir' : i.1 < r.1 := hir
    simpa [L, Nat.zero_add] using newtonBasisPoly_eval_zero_of_lt t 0 r.1 i.1 hir'
  have hL_det : L.det = ∏ r : Fin n, ∏ l ∈ Finset.range r.1, (t r.1 - t l) := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_congr rfl ?_
    intro r _
    simpa [L, Nat.zero_add] using newtonBasisPoly_eval t 0 r.1 (t r.1)
  rw [hmul, Matrix.det_mul, hL_det]

end Erdos477Proofs

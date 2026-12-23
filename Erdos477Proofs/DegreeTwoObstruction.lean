/-
Copyright 2026 The Formal Conjectures Authors, Tyler Wildberger, and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-!
# Complete Degree-2 Obstruction for Erdős Problem #477 (`DegreeTwoObstruction.lean`)

Proves unconditionally that *no* quadratic polynomial `f : ℤ[X]` (`f.degree = 2`) admits an
additive tiling complement `A ⊆ ℤ` giving every integer `z ∈ ℤ` a unique representation
`z = a + f(x)` (`a ∈ A`, `f(x) ∈ Set.range f.eval`), together with the two `FormalConjectures`
quadratic specializations `erdos_477.variants.S_sq` and
`erdos_477.variants.degree_two_dvd_condition_b_ne_zero`.
-/

@[expose] public section

open Polynomial Set

namespace Erdos477Proofs

/-- Uniform quadratic lower bound when `1 ≤ c₂`: `c₂ x² + c₁ x + c₀ ≥ c₀ - c₁²` for all `x : ℤ`. -/
private lemma quadratic_lower_bound {c₂ c₁ c₀ : ℤ} (hc₂ : 1 ≤ c₂) (x : ℤ) :
    c₀ - c₁ ^ 2 ≤ c₂ * x ^ 2 + c₁ * x + c₀ := by
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have hmul : -( |c₁| * |x| ) ≤ c₁ * x := by
    have h1 : -(c₁ * x) ≤ |c₁ * x| := neg_le_abs (c₁ * x)
    rw [abs_mul] at h1
    linarith
  by_cases hle : |x| ≤ |c₁|
  · have h1 : |c₁| * |x| ≤ |c₁| * |c₁| :=
      mul_le_mul_of_nonneg_left hle (abs_nonneg c₁)
    have h2 : |c₁| * |c₁| = c₁ ^ 2 := by
      calc |c₁| * |c₁| = |c₁| ^ 2 := (sq |c₁|).symm
        _ = c₁ ^ 2 := sq_abs c₁
    have h3 : 0 ≤ c₂ * x ^ 2 := mul_nonneg (by omega) (sq_nonneg x)
    linarith
  · push Not at hle
    have h1 : |c₁| * |x| ≤ |x| * |x| :=
      mul_le_mul_of_nonneg_right (le_of_lt hle) (abs_nonneg x)
    have h2 : |x| * |x| = x ^ 2 := by
      calc |x| * |x| = |x| ^ 2 := (sq |x|).symm
        _ = x ^ 2 := hx2
    have h3 : 1 * x ^ 2 ≤ c₂ * x ^ 2 :=
      mul_le_mul_of_nonneg_right hc₂ (sq_nonneg x)
    have h4 : 0 ≤ c₁ ^ 2 := sq_nonneg c₁
    linarith

/-- Uniform quadratic upper bound when `c₂ ≤ -1`: `c₂ x² + c₁ x + c₀ ≤ c₀ + c₁²` for all `x : ℤ`. -/
private lemma quadratic_upper_bound {c₂ c₁ c₀ : ℤ} (hc₂ : c₂ ≤ -1) (x : ℤ) :
    c₂ * x ^ 2 + c₁ * x + c₀ ≤ c₀ + c₁ ^ 2 := by
  have h := quadratic_lower_bound (c₂ := -c₂) (c₁ := -c₁) (c₀ := -c₀) (by omega) x
  linarith

/-- Any additive complement `A ⊆ ℤ` covering all of `ℤ` with a quadratic image `{c₂ x² + c₁ x + c₀}`
(`c₂ ≠ 0`) must be infinite. -/
private lemma infinite_of_quadratic_cover {c₂ c₁ c₀ : ℤ} (hc₂ : c₂ ≠ 0) {A : Set ℤ}
    (hcover : ∀ z : ℤ, ∃ a ∈ A, ∃ x : ℤ, z = a + (c₂ * x ^ 2 + c₁ * x + c₀)) :
    A.Infinite := by
  intro hfin
  rcases A.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨a, ha, _⟩ := hcover 0
    exact ha
  · let S : Finset ℤ := hfin.toFinset
    have hSne : S.Nonempty := by
      rcases hne with ⟨a₀, ha₀⟩
      exact ⟨a₀, hfin.mem_toFinset.mpr ha₀⟩
    by_cases hpos : 0 < c₂
    · let mA : ℤ := S.min' hSne
      obtain ⟨a, ha, x, hz⟩ := hcover (mA + (c₀ - c₁ ^ 2) - 1)
      have hmA : mA ≤ a := S.min'_le a (hfin.mem_toFinset.mpr ha)
      have hq : c₀ - c₁ ^ 2 ≤ c₂ * x ^ 2 + c₁ * x + c₀ :=
        quadratic_lower_bound (by omega) x
      linarith
    · have hneg : c₂ ≤ -1 := by omega
      let MA : ℤ := S.max' hSne
      obtain ⟨a, ha, x, hz⟩ := hcover (MA + (c₀ + c₁ ^ 2) + 1)
      have hMA : a ≤ MA := S.le_max' a (hfin.mem_toFinset.mpr ha)
      have hq : c₂ * x ^ 2 + c₁ * x + c₀ ≤ c₀ + c₁ ^ 2 :=
        quadratic_upper_bound hneg x
      linarith

/-- Pigeonhole mod `|m|` (`m ≠ 0`): any infinite `A ⊆ ℤ` contains two distinct elements `a₁ ≠ a₂`
whose difference is a positive multiple `m * k` (`k ≥ 1`) of `m`. -/
private lemma exists_diff_pos_mul_of_infinite {A : Set ℤ} (hA : A.Infinite) {m : ℤ} (hm : m ≠ 0) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ k : ℤ, 1 ≤ k ∧ a₁ ≠ a₂ ∧ a₁ - a₂ = m * k := by
  have habs : 0 < |m| := abs_pos.mpr hm
  let n : ℕ := |m|.toNat
  have hn : (n : ℤ) = |m| := Int.toNat_of_nonneg (le_of_lt habs)
  let g : ℤ → Fin n := fun a =>
    ⟨(a % |m|).toNat, by
      have h0 : 0 ≤ a % |m| := Int.emod_nonneg a (ne_of_gt habs)
      have hlt : a % |m| < |m| := Int.emod_lt_of_pos a habs
      omega⟩
  have hnot_inj : ¬ Set.InjOn g A := by
    intro hinj
    exact hA ((Set.toFinite (g '' A)).of_finite_image hinj)
  rw [Set.InjOn] at hnot_inj
  push Not at hnot_inj
  obtain ⟨u, hu, v, hv, hgeq, hne⟩ := hnot_inj
  have hmod : u % |m| = v % |m| := by
    have hval : (u % |m|).toNat = (v % |m|).toNat := congrArg Fin.val hgeq
    have hu0 : 0 ≤ u % |m| := Int.emod_nonneg u (ne_of_gt habs)
    have hv0 : 0 ≤ v % |m| := Int.emod_nonneg v (ne_of_gt habs)
    omega
  have hdvd_abs : |m| ∣ (u - v) := by
    have hsub : (u - v) % |m| = 0 := by
      rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
    exact Int.dvd_of_emod_eq_zero hsub
  have hdvd : m ∣ (u - v) := by
    rcases le_total 0 m with hm0 | hm0
    · rwa [abs_of_nonneg hm0] at hdvd_abs
    · rw [abs_of_nonpos hm0] at hdvd_abs
      exact neg_dvd.mp hdvd_abs
  obtain ⟨t, ht⟩ := hdvd
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0, mul_zero] at ht
    exact hne (sub_eq_zero.mp ht)
  by_cases ht_pos : 0 < t
  · exact ⟨u, hu, v, hv, t, by omega, hne, ht⟩
  · refine ⟨v, hv, u, hu, -t, by omega, hne.symm, ?_⟩
    linarith

/-- Core obstruction for any function `φ : ℤ → ℤ` of the form `φ(x) = c₂ x² + c₁ x + c₀` (`c₂ ≠ 0`). -/
public theorem quadratic_fn_no_complement {c₂ c₁ c₀ : ℤ} (hc₂ : c₂ ≠ 0) {φ : ℤ → ℤ}
    (hφ : ∀ x : ℤ, φ x = c₂ * x ^ 2 + c₁ * x + c₀) (A : Set ℤ) :
    ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range φ), z = a.1 + a.2 := by
  by_contra! hall
  have hcover : ∀ z : ℤ, ∃ a ∈ A, ∃ x : ℤ, z = a + (c₂ * x ^ 2 + c₁ * x + c₀) := by
    intro z
    obtain ⟨⟨a, b⟩, ⟨⟨ha, ⟨x, rfl⟩⟩, hsum⟩, _⟩ := hall z
    exact ⟨a, ha, x, by rw [hsum, hφ x]⟩
  have hinf : A.Infinite := infinite_of_quadratic_cover hc₂ hcover
  by_cases hc₁ : c₁ = 0
  · obtain ⟨a₁, ha₁, a₂, ha₂, k, hk, hne, hdiff⟩ :=
      exists_diff_pos_mul_of_infinite hinf (m := 4 * c₂) (by omega)
    let z : ℤ := a₁ + φ (k - 1)
    obtain ⟨p, hp, huniq⟩ := hall z
    have hsum₂ : z = a₂ + φ (k + 1) := by
      dsimp [z]
      rw [hφ (k - 1), hφ (k + 1), hc₁]
      linarith
    have hp₁ : (a₁, φ (k - 1)) = p :=
      huniq (a₁, φ (k - 1)) ⟨⟨ha₁, ⟨k - 1, rfl⟩⟩, rfl⟩
    have hp₂ : (a₂, φ (k + 1)) = p :=
      huniq (a₂, φ (k + 1)) ⟨⟨ha₂, ⟨k + 1, rfl⟩⟩, hsum₂⟩
    have heq : (a₁, φ (k - 1)) = (a₂, φ (k + 1)) := hp₁.trans hp₂.symm
    exact hne (congrArg Prod.fst heq)
  · obtain ⟨a₁, ha₁, a₂, ha₂, k, hk, hne, hdiff⟩ :=
      exists_diff_pos_mul_of_infinite hinf (m := 2 * c₁) (by omega)
    let z : ℤ := a₁ + φ (-k)
    obtain ⟨p, hp, huniq⟩ := hall z
    have hsum₂ : z = a₂ + φ k := by
      dsimp [z]
      rw [hφ (-k), hφ k]
      linarith
    have hp₁ : (a₁, φ (-k)) = p :=
      huniq (a₁, φ (-k)) ⟨⟨ha₁, ⟨-k, rfl⟩⟩, rfl⟩
    have hp₂ : (a₂, φ k) = p :=
      huniq (a₂, φ k) ⟨⟨ha₂, ⟨k, rfl⟩⟩, hsum₂⟩
    have heq : (a₁, φ (-k)) = (a₂, φ k) := hp₁.trans hp₂.symm
    exact hne (congrArg Prod.fst heq)

/-- Complete degree-2 obstruction: no `f : ℤ[X]` of degree `2` admits a unique additive tiling
complement `A ⊆ ℤ`. -/
public theorem degree_two_no_complement_main (f : ℤ[X]) (hf : f.degree = 2) :
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 := by
  have hnat : f.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hf
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.degree_zero] at hf
    exact absurd hf (by decide)
  have hc₂ : f.coeff 2 ≠ 0 := by
    rw [← hnat]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have heval : ∀ x : ℤ, f.eval x = f.coeff 2 * x ^ 2 + f.coeff 1 * x + f.coeff 0 := by
    intro x
    rw [Polynomial.eval_eq_sum_range, hnat]
    simp [Finset.sum_range_succ]
    ring
  exact quadratic_fn_no_complement hc₂ heval

/-- `S_sq` specialization (`f = X ^ 2 : ℤ[X]`). -/
public theorem s_sq_no_complement :
    letI f := (X : ℤ[X]) ^ 2
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 := by
  refine quadratic_fn_no_complement (c₂ := 1) (c₁ := 0) (c₀ := 0) one_ne_zero ?_
  intro x
  simp

/-- `degree_two_dvd_condition_b_ne_zero` specialization (`f = a • X ^ 2 + b • X + C c`). -/
public theorem degree_two_dvd_b_ne_zero_no_complement {a b c : ℤ}
    (ha : a ≠ 0) (_hb : b ≠ 0) (_hab : a ∣ b) :
    let f := a • X ^ 2 + b • X + C c
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 := by
  refine quadratic_fn_no_complement (c₂ := a) (c₁ := b) (c₀ := c) ha ?_
  intro x
  simp [smul_eq_C_mul]

end Erdos477Proofs

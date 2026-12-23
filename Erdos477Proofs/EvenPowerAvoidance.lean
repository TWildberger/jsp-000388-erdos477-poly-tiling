/-
Copyright 2026 The Formal Conjectures Authors, Tyler Wildberger, and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Erdos477Proofs.GreedyTiling
import Mathlib.Algebra.Order.Floor.Semiring
import Erdos477Proofs.FermatCurveWronskian
import Mathlib.Tactic

/-!
# Even-Power Greedy Difference Avoidance and Resolution of Erdős Problem #477

Proves `HasGreedyAvoidance (Set.range ((X : ℤ[X]) ^ 50).eval)` unconditionally over stock Mathlib
by combining:
1. Elementary Archimedean localization of solutions `(x, y)` to `x⁵⁰ - y⁵⁰ = m⁵⁰ - c`
   (`m ∈ [R⁴⁹⁰, 2 R⁴⁹⁰]`, `c ∉ B`) into `R⁴⁸⁰ ≤ y < x ≤ 9 R⁵⁰⁰` and `m < x`.
2. Projective injectivity and `1 / (81 R¹⁰⁰⁰)` rational coordinate separation on the two symmetric
   Fermat branches `(m / x)⁵⁰ ≤ 3 / 4` and `(y / x)⁵⁰ ≤ 3 / 4`.
3. Three uniform rational-exponent-free grids (`D₃` on Collar 1 `t ≤ 1 / R` with `R⁴⁸⁷ + 1` bins;
   `D₃` on Collar 2 `|1 - 2 t⁵⁰| ≤ 1 / R` with `2⁷⁴ R⁴⁸⁹ + 1` bins; and `D₆` Wronskian exclusion
   on the Main Bulk with `R⁴⁰⁹ + 1` bins), bounding bad candidates per `c ∈ C` by `O(R⁴⁸⁹) ≪ R⁴⁹⁰`.
4. `exists_unique_complement_of_hasGreedyAvoidance` (`GreedyTiling.lean`), discharging both
   `Erdos477.erdos_477` and `Erdos477.erdos_477.variants.monomial`.
-/

@[expose] public section

open Polynomial Set
open scoped Classical

namespace Erdos477Proofs

/-- Value set `B₅₀ := Set.range ((X : ℤ[X]) ^ 50).eval = { (n : ℤ) ^ 50 | n : ℕ }`. -/
public noncomputable def pow50Set : Set ℤ :=
  Set.range ((X : ℤ[X]) ^ 50).eval

private lemma mem_pow50Set_iff (b : ℤ) :
    b ∈ pow50Set ↔ ∃ n : ℕ, b = (n : ℤ) ^ 50 := by
  unfold pow50Set
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z.natAbs, ?_⟩
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    have hsq : ((z.natAbs : ℤ) ^ 2) = z ^ 2 := Int.natAbs_sq z
    calc z ^ 50 = (z ^ 2) ^ 25 := by ring
      _ = ((z.natAbs : ℤ) ^ 2) ^ 25 := by rw [hsq]
      _ = (z.natAbs : ℤ) ^ 50 := by ring
  · rintro ⟨n, rfl⟩
    exact ⟨(n : ℤ), by simp⟩

private lemma zero_mem_pow50Set : (0 : ℤ) ∈ pow50Set :=
  (mem_pow50Set_iff 0).mpr ⟨0, by norm_num⟩

private lemma nat_one_le_pow_any (a n : ℕ) (ha : 0 < a) : 1 ≤ a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      exact Nat.mul_le_mul ih ha

private lemma nat_pow_le_pow_right_any (a m : ℕ) (ha : 0 < a) :
    ∀ n : ℕ, m ≤ n → a ^ m ≤ a ^ n := by
  intro n
  induction n with
  | zero =>
      intro hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      rw [hm0]
  | succ n ih =>
      intro hm
      rcases Nat.of_le_succ hm with hle | rfl
      · calc a ^ m ≤ a ^ n := ih hle
          _ = a ^ n * 1 := (Nat.mul_one _).symm
          _ ≤ a ^ n * a := Nat.mul_le_mul_left (a ^ n) ha
          _ = a ^ (n + 1) := (pow_succ a n).symm
      · exact le_rfl

/-! ### Finite Combinatorial Bin-Counting and Strictly Monotone Extraction -/

/-- From any `F : Finset ℕ` on which `t : ℕ → ℝ` is injective, if `n ≤ F.card`, we can extract a
strictly `t`-increasing tuple `g : Fin n → ℕ` in `F`. -/
private lemma exists_strictMono_fin_of_injOn :
    ∀ (n : ℕ) (F : Finset ℕ) (t : ℕ → ℝ),
      (∀ a ∈ F, ∀ b ∈ F, t a = t b → a = b) → n ≤ F.card →
      ∃ g : Fin n → ℕ, (∀ i, g i ∈ F) ∧ (∀ i j : Fin n, i < j → t (g i) < t (g j)) := by
  intro n
  induction n with
  | zero =>
      intro F t _ _
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
      intro F t hinj hcard
      have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
      let T : Finset ℝ := F.image t
      have hT_ne : T.Nonempty := hF_ne.image t
      let tmax : ℝ := T.max' hT_ne
      have htmax_mem : tmax ∈ T := T.max'_mem hT_ne
      obtain ⟨amax, hamax_F, hamax_eq⟩ := Finset.mem_image.mp htmax_mem
      let F' : Finset ℕ := F.erase amax
      have hinj' : ∀ a ∈ F', ∀ b ∈ F', t a = t b → a = b :=
        fun a ha b hb h => hinj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) h
      have hcard' : n ≤ F'.card := by
        have hcard_eq : F'.card = F.card - 1 := Finset.card_erase_of_mem hamax_F
        omega
      obtain ⟨g', hg'_mem, hg'_mono⟩ := ih F' t hinj' hcard'
      let g : Fin (n + 1) → ℕ := Fin.snoc g' amax
      refine ⟨g, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [g, hamax_F]
        · intro i₀
          simp [g, Finset.mem_of_mem_erase (hg'_mem i₀)]
      · intro i j
        refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · refine Fin.lastCases ?_ (fun i₀ => ?_) i
          · intro hij
            exact absurd hij (lt_irrefl _)
          · intro _
            simp only [g, Fin.snoc_last, Fin.snoc_castSucc]
            have hmem' : g' i₀ ∈ F' := hg'_mem i₀
            have hne_amax : g' i₀ ≠ amax := (Finset.mem_erase.mp hmem').1
            have hle_max : t (g' i₀) ≤ tmax :=
              T.le_max' (t (g' i₀)) (Finset.mem_image_of_mem t (Finset.mem_of_mem_erase hmem'))
            rw [← hamax_eq] at hle_max
            have hne_t : t (g' i₀) ≠ t amax := by
              intro heq
              exact hne_amax (hinj _ (Finset.mem_of_mem_erase hmem') _ hamax_F heq)
            exact lt_of_le_of_ne hle_max hne_t
        · refine Fin.lastCases ?_ (fun i₀ => ?_) i
          · intro hij
            exact absurd hij (not_lt_of_ge (Fin.le_last _))
          · intro hlt
            simp only [g, Fin.snoc_castSucc]
            exact hg'_mono i₀ j₀ (Fin.castSucc_lt_castSucc_iff.mp hlt)

/-- General fiber-sum cardinality bound: if `bin : ℕ → ℕ` maps `S` into `Bins` and each fiber in
`S` has cardinality `≤ k`, then `S.card ≤ k * Bins.card`. -/
private lemma card_le_mul_of_fiber_bound (S Bins : Finset ℕ) (bin : ℕ → ℕ) (k : ℕ)
    (hmaps : ∀ m ∈ S, bin m ∈ Bins)
    (hfiber : ∀ b ∈ Bins, (S.filter (fun m => bin m = b)).card ≤ k) :
    S.card ≤ k * Bins.card := by
  have hsum : S.card = ∑ b ∈ Bins, (S.filter (fun m => bin m = b)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext m
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hm => ⟨bin m, hmaps m hm, hm, rfl⟩, fun ⟨_, _, hm, _⟩ => hm⟩
    · intro b₁ _ b₂ _ hne
      exact Finset.disjoint_left.mpr fun m hm₁ hm₂ =>
        hne ((Finset.mem_filter.mp hm₁).2.symm.trans (Finset.mem_filter.mp hm₂).2)
  rw [hsum]
  calc ∑ b ∈ Bins, (S.filter (fun m => bin m = b)).card
      ≤ ∑ _b ∈ Bins, k := Finset.sum_le_sum hfiber
    _ = k * Bins.card := by simp [Nat.mul_comm]

/-! ### Elementary Integer Power Gap and Archimedean Localization for `x⁵⁰ = m⁵⁰ + y⁵⁰ - c` -/

private lemma int_pow50_sub_ge_pow49 {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    b ^ 49 ≤ b ^ 50 - a ^ 50 := by
  have hb0 : 0 ≤ b := by linarith
  have hfac : b ^ 50 - a ^ 50 =
      (∑ j ∈ Finset.range 50, b ^ j * a ^ (49 - j)) * (b - a) := by
    simpa using (geom_sum₂_mul b a 50).symm
  have hsum_lo : b ^ 49 ≤ ∑ j ∈ Finset.range 50, b ^ j * a ^ (49 - j) := by
    have hmem : (49 : ℕ) ∈ Finset.range 50 := Finset.mem_range.mpr (by omega)
    have hnonneg : ∀ j ∈ Finset.range 50, 0 ≤ b ^ j * a ^ (49 - j) :=
      fun j _ => mul_nonneg (pow_nonneg hb0 j) (pow_nonneg ha _)
    calc b ^ 49 = b ^ 49 * a ^ (49 - 49) := by simp
      _ ≤ ∑ j ∈ Finset.range 50, b ^ j * a ^ (49 - j) := Finset.single_le_sum hnonneg hmem
  have hba : 1 ≤ b - a := by omega
  rw [hfac]
  calc b ^ 49 = b ^ 49 * 1 := (mul_one _).symm
    _ ≤ (∑ j ∈ Finset.range 50, b ^ j * a ^ (49 - j)) * (b - a) :=
        mul_le_mul hsum_lo hba zero_le_one (le_trans (pow_nonneg hb0 49) hsum_lo)

private lemma int_le_of_pow_le_pow_pos {n : ℕ} (hn : 1 ≤ n) {a b : ℤ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hpow : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra! hlt
  have : b ^ n < a ^ n := pow_lt_pow_left₀ hlt hb (by omega)
  omega

/-- Archimedean localization of any nonnegative solution `(x, y)` to `x⁵⁰ - y⁵⁰ = m⁵⁰ - c` when
`c ∉ pow50Set`, `R ≥ 4`, `|c| < R⁴⁹⁰`, and `m ∈ [R⁴⁹⁰, 2 R⁴⁹⁰]`:
`(m : ℤ) < x`, `R⁴⁸⁰ ≤ y < x`, and `x ≤ 9 R⁵⁰⁰`. -/
private lemma localize_pow50_solution {c : ℤ} (hc : c ∉ pow50Set) {R m : ℕ}
    (hR4 : 4 ≤ R) (hc_bound : |c| < (R : ℤ) ^ 490)
    (hm_lo : R ^ 490 ≤ m) (hm_hi : m ≤ 2 * R ^ 490)
    {xn yn : ℕ} (heq : (xn : ℤ) ^ 50 - (yn : ℤ) ^ 50 = (m : ℤ) ^ 50 - c) :
    (m : ℤ) < (xn : ℤ) ∧ (R : ℤ) ^ 480 ≤ (yn : ℤ) ∧ (yn : ℤ) < (xn : ℤ) ∧
      (xn : ℤ) ≤ 9 * (R : ℤ) ^ 500 := by
  have hx0 : (0 : ℤ) ≤ (xn : ℤ) := Nat.cast_nonneg xn
  have hy0 : (0 : ℤ) ≤ (yn : ℤ) := Nat.cast_nonneg yn
  have hR_ge4 : (4 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR4
  have hmz_lo : (R : ℤ) ^ 490 ≤ (m : ℤ) := by exact_mod_cast hm_lo
  have hmz_hi : (m : ℤ) ≤ 2 * (R : ℤ) ^ 490 := by exact_mod_cast hm_hi
  set x : ℤ := (xn : ℤ)
  set y : ℤ := (yn : ℤ)
  set mz : ℤ := (m : ℤ)
  set Rz : ℤ := (R : ℤ)
  have hR490_pos : (1 : ℤ) ≤ Rz ^ 490 := one_le_pow₀ (by omega)
  have hc_abs : -Rz ^ 490 < c ∧ c < Rz ^ 490 := abs_lt.mp hc_bound
  have hm49_gt : Rz ^ 490 < mz ^ 49 := by
    calc Rz ^ 490 = Rz ^ 490 * 1 := (mul_one _).symm
      _ < Rz ^ 490 * (Rz ^ 490) ^ 48 := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          have : (4 : ℤ) ≤ Rz ^ 490 := by
            calc (4 : ℤ) = 4 ^ 1 := by norm_num
              _ ≤ Rz ^ 1 := pow_le_pow_left₀ (by omega) hR_ge4 1
              _ ≤ Rz ^ 490 := pow_le_pow_right₀ (by omega) (by omega)
          calc (1 : ℤ) < 4 ^ 1 := by norm_num
            _ ≤ (Rz ^ 490) ^ 1 := pow_le_pow_left₀ (by omega) this 1
            _ ≤ (Rz ^ 490) ^ 48 := pow_le_pow_right₀ (by omega) (by omega)
      _ = (Rz ^ 490) ^ 49 := by ring
      _ ≤ mz ^ 49 := pow_le_pow_left₀ (by positivity) hmz_lo 49
  -- 1. `mz < x`
  have hmx : mz < x := by
    rcases lt_trichotomy x mz with hlt | hEq | hgt
    · exfalso
      have hgap := int_pow50_sub_ge_pow49 hx0 hlt
      have hy50_nonneg : 0 ≤ y ^ 50 := pow_nonneg hy0 50
      linarith
    · exfalso
      have hcy : c = y ^ 50 := by rw [hEq] at heq; linarith
      exact hc ((mem_pow50Set_iff c).mpr ⟨yn, hcy⟩)
    · exact hgt
  -- 2. `y < x`
  have hyx : y < x := by
    by_contra! hxy
    have hx_le_y : x ^ 50 ≤ y ^ 50 := pow_le_pow_left₀ hx0 hxy 50
    have hm50_gt : c < mz ^ 50 := by
      have : mz ^ 49 ≤ mz ^ 50 := by
        calc mz ^ 49 = mz ^ 49 * 1 := (mul_one _).symm
          _ ≤ mz ^ 49 * mz := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = mz ^ 50 := by ring
      linarith
    linarith
  -- 3. `x ≤ 9 * Rz ^ 500`
  have hx_hi : x ≤ 9 * Rz ^ 500 := by
    have hgap := int_pow50_sub_ge_pow49 hy0 hyx
    have hm50_hi : mz ^ 50 ≤ (2 : ℤ) ^ 50 * Rz ^ 24500 := by
      calc mz ^ 50 ≤ (2 * Rz ^ 490) ^ 50 := pow_le_pow_left₀ (by linarith) hmz_hi 50
        _ = (2 : ℤ) ^ 50 * Rz ^ 24500 := by ring
    have hc_hi : -c ≤ Rz ^ 24500 := by
      calc -c ≤ Rz ^ 490 := by linarith
        _ ≤ Rz ^ 24500 := pow_le_pow_right₀ (by omega) (by omega)
    have hconst : (2 : ℤ) ^ 50 + 1 ≤ (9 : ℤ) ^ 49 := by norm_num
    have hx49_le : x ^ 49 ≤ (9 * Rz ^ 500) ^ 49 := by
      calc x ^ 49 ≤ x ^ 50 - y ^ 50 := hgap
        _ = mz ^ 50 - c := heq
        _ ≤ ((2 : ℤ) ^ 50 + 1) * Rz ^ 24500 := by linarith
        _ ≤ (9 : ℤ) ^ 49 * Rz ^ 24500 :=
            mul_le_mul_of_nonneg_right hconst (pow_nonneg (by omega) 24500)
        _ = (9 * Rz ^ 500) ^ 49 := by ring
    exact int_le_of_pow_le_pow_pos (by omega) hx0 (by positivity) hx49_le
  -- 4. `Rz ^ 480 ≤ y`
  have hy_lo : Rz ^ 480 ≤ y := by
    have hgap := int_pow50_sub_ge_pow49 (by linarith) hmx
    have hx49_lo : Rz ^ 24010 ≤ x ^ 49 := by
      calc Rz ^ 24010 = (Rz ^ 490) ^ 49 := by ring
        _ ≤ x ^ 49 := pow_le_pow_left₀ (by positivity) (by linarith) 49
    have hR_split : 2 * Rz ^ 24000 ≤ Rz ^ 24010 := by
      calc 2 * Rz ^ 24000 ≤ 4 ^ 10 * Rz ^ 24000 := by
            refine mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by omega) _)
        _ ≤ Rz ^ 10 * Rz ^ 24000 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by omega) hR_ge4 10)
              (pow_nonneg (by omega) _)
        _ = Rz ^ 24010 := by ring
    have hc_le : |c| ≤ Rz ^ 24000 := by
      calc |c| ≤ Rz ^ 490 := le_of_lt hc_bound
        _ ≤ Rz ^ 24000 := pow_le_pow_right₀ (by omega) (by omega)
    have hy50_lo : (Rz ^ 480) ^ 50 ≤ y ^ 50 := by
      have h1 : x ^ 49 ≤ y ^ 50 - c := by linarith
      have h2 : -c ≤ |c| := neg_le_abs c
      calc (Rz ^ 480) ^ 50 = Rz ^ 24000 := by ring
        _ ≤ Rz ^ 24010 - |c| := by linarith
        _ ≤ x ^ 49 - |c| := by linarith
        _ ≤ y ^ 50 := by linarith
    exact int_le_of_pow_le_pow_pos (by omega) (by positivity) hy0 hy50_lo
  exact ⟨hmx, hy_lo, hyx, hx_hi⟩

/-- Projective uniqueness on `x⁵⁰ = m⁵⁰ + y⁵⁰ - c` (`c ≠ 0`): if `(m₁ / x₁, y₁ / x₁) = (m₂ / x₂, y₂ / x₂)`
with `x₁, x₂ ≥ 1`, then `m₁ = m₂`. -/
private lemma eq_of_same_ratios {c : ℤ} (hc0 : c ≠ 0)
    {x₁ m₁ y₁ x₂ m₂ y₂ : ℤ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂)
    (heq₁ : x₁ ^ 50 - y₁ ^ 50 = m₁ ^ 50 - c)
    (heq₂ : x₂ ^ 50 - y₂ ^ 50 = m₂ ^ 50 - c)
    (hrm : (m₁ : ℝ) / (x₁ : ℝ) = (m₂ : ℝ) / (x₂ : ℝ))
    (hry : (y₁ : ℝ) / (x₁ : ℝ) = (y₂ : ℝ) / (x₂ : ℝ)) :
    m₁ = m₂ := by
  have hx₁r : (x₁ : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast hx₁
    linarith
  have hx₂r : (x₂ : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (x₂ : ℝ) := by exact_mod_cast hx₂
    linarith
  have hmx_r : (m₁ : ℝ) * (x₂ : ℝ) = (m₂ : ℝ) * (x₁ : ℝ) :=
    (div_eq_div_iff hx₁r hx₂r).mp hrm
  have hyx_r : (y₁ : ℝ) * (x₂ : ℝ) = (y₂ : ℝ) * (x₁ : ℝ) :=
    (div_eq_div_iff hx₁r hx₂r).mp hry
  have hmx : m₁ * x₂ = m₂ * x₁ := by exact_mod_cast hmx_r
  have hyx : y₁ * x₂ = y₂ * x₁ := by exact_mod_cast hyx_r
  have hmx50 : m₁ ^ 50 * x₂ ^ 50 = m₂ ^ 50 * x₁ ^ 50 := by
    calc m₁ ^ 50 * x₂ ^ 50 = (m₁ * x₂) ^ 50 := (mul_pow m₁ x₂ 50).symm
      _ = (m₂ * x₁) ^ 50 := by rw [hmx]
      _ = m₂ ^ 50 * x₁ ^ 50 := mul_pow m₂ x₁ 50
  have hyx50 : y₁ ^ 50 * x₂ ^ 50 = y₂ ^ 50 * x₁ ^ 50 := by
    calc y₁ ^ 50 * x₂ ^ 50 = (y₁ * x₂) ^ 50 := (mul_pow y₁ x₂ 50).symm
      _ = (y₂ * x₁) ^ 50 := by rw [hyx]
      _ = y₂ ^ 50 * x₁ ^ 50 := mul_pow y₂ x₁ 50
  have hc_eq : c * x₂ ^ 50 = c * x₁ ^ 50 := by
    have h1 : c * x₂ ^ 50 = (m₁ ^ 50 + y₁ ^ 50 - x₁ ^ 50) * x₂ ^ 50 := by
      congr 1; linarith
    have h2 : c * x₁ ^ 50 = (m₂ ^ 50 + y₂ ^ 50 - x₂ ^ 50) * x₁ ^ 50 := by
      congr 1; linarith
    rw [h1, h2]
    linarith
  have hx50_eq : x₂ ^ 50 = x₁ ^ 50 := mul_left_cancel₀ hc0 hc_eq
  have hx_eq : x₁ = x₂ := by
    have hle1 : x₁ ≤ x₂ :=
      int_le_of_pow_le_pow_pos (n := 50) (by omega) (by omega) (by omega) (by linarith)
    have hle2 : x₂ ≤ x₁ :=
      int_le_of_pow_le_pow_pos (n := 50) (by omega) (by omega) (by omega) (by linarith)
    omega
  rw [hx_eq] at hmx
  exact mul_right_cancel₀ (by omega : x₂ ≠ 0) hmx

/-- Rational separation: if `1 ≤ x₁, x₂ ≤ X_hi` and `(u₁ : ℝ) / x₁ ≠ (u₂ : ℝ) / x₂`, then
`|(u₁ : ℝ) / x₁ - (u₂ : ℝ) / x₂| ≥ 1 / X_hi²`. -/
private lemma rat_ratio_gap {x₁ u₁ x₂ u₂ : ℤ} {X_hi : ℝ}
    (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂)
    (hx₁_hi : (x₁ : ℝ) ≤ X_hi) (hx₂_hi : (x₂ : ℝ) ≤ X_hi)
    (hne : (u₁ : ℝ) / (x₁ : ℝ) ≠ (u₂ : ℝ) / (x₂ : ℝ)) :
    1 / X_hi ^ 2 ≤ |(u₁ : ℝ) / (x₁ : ℝ) - (u₂ : ℝ) / (x₂ : ℝ)| := by
  have hx₁_pos : (0 : ℝ) < (x₁ : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hx₁)
  have hx₂_pos : (0 : ℝ) < (x₂ : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hx₂)
  have hcross_ne : u₁ * x₂ - u₂ * x₁ ≠ 0 := by
    intro h0
    have hcr : (u₁ : ℝ) * (x₂ : ℝ) = (u₂ : ℝ) * (x₁ : ℝ) := by
      exact_mod_cast sub_eq_zero.mp h0
    exact hne ((div_eq_div_iff (ne_of_gt hx₁_pos) (ne_of_gt hx₂_pos)).mpr hcr)
  have hnum_ge1 : (1 : ℝ) ≤ |((u₁ * x₂ - u₂ * x₁ : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hcross_ne
  have hdiff : (u₁ : ℝ) / (x₁ : ℝ) - (u₂ : ℝ) / (x₂ : ℝ) =
      ((u₁ * x₂ - u₂ * x₁ : ℤ) : ℝ) / ((x₁ : ℝ) * (x₂ : ℝ)) := by
    push_cast
    field_simp [ne_of_gt hx₁_pos, ne_of_gt hx₂_pos]
  rw [hdiff, abs_div, abs_of_pos (mul_pos hx₁_pos hx₂_pos)]
  have hden_le : (x₁ : ℝ) * (x₂ : ℝ) ≤ X_hi ^ 2 := by
    rw [sq]
    exact mul_le_mul hx₁_hi hx₂_hi (le_of_lt hx₂_pos) (le_trans (le_of_lt hx₁_pos) hx₁_hi)
  have hX2_pos : 0 < X_hi ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hx₁_pos hx₁_hi)
  calc 1 / X_hi ^ 2 ≤ 1 / ((x₁ : ℝ) * (x₂ : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hx₁_pos hx₂_pos) hden_le
    _ ≤ |((u₁ * x₂ - u₂ * x₁ : ℤ) : ℝ)| / ((x₁ : ℝ) * (x₂ : ℝ)) :=
        div_le_div_of_nonneg_right hnum_ge1 (le_of_lt (mul_pos hx₁_pos hx₂_pos))

/-! ### Collar 2 Width Bound (`|1 - 2 t⁵⁰| ≤ ε ≤ 1 / 4 ⟹ t ≥ 1 / 2` and Span `≤ 2⁴⁹ * ε`) -/

private lemma collar2_lower_and_span {t₁ t₂ ε : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁2 : t₁ ≤ t₂) (hε_hi : ε ≤ 1 / 4)
    (hc₁ : |1 - 2 * t₁ ^ 50| ≤ ε) (hc₂ : |1 - 2 * t₂ ^ 50| ≤ ε) :
    (1 : ℝ) / 2 ≤ t₁ ∧ t₂ - t₁ ≤ (2 : ℝ) ^ 49 * ε := by
  have ht₁50_lo : (1 : ℝ) / 4 ≤ t₁ ^ 50 := by
    linarith [abs_le.mp hc₁]
  have ht₁_half : (1 : ℝ) / 2 ≤ t₁ := by
    by_contra! hlt
    have h1 : t₁ ^ 50 < ((1 : ℝ) / 2) ^ 50 := pow_lt_pow_left₀ hlt ht₁0 (by omega)
    have h2 : ((1 : ℝ) / 2) ^ 50 ≤ (1 : ℝ) / 4 := by norm_num
    linarith
  refine ⟨ht₁_half, ?_⟩
  have hpow_diff : t₂ ^ 50 - t₁ ^ 50 ≤ ε := by
    linarith [abs_le.mp hc₁, abs_le.mp hc₂]
  have hfac : t₂ ^ 50 - t₁ ^ 50 =
      (∑ j ∈ Finset.range 50, t₂ ^ j * t₁ ^ (49 - j)) * (t₂ - t₁) := by
    simpa using (geom_sum₂_mul t₂ t₁ 50).symm
  have hsum_lo : ((1 : ℝ) / 2) ^ 49 ≤ ∑ j ∈ Finset.range 50, t₂ ^ j * t₁ ^ (49 - j) := by
    have hmem : (0 : ℕ) ∈ Finset.range 50 := Finset.mem_range.mpr (by omega)
    have hnonneg : ∀ j ∈ Finset.range 50, 0 ≤ t₂ ^ j * t₁ ^ (49 - j) :=
      fun j _ => mul_nonneg (pow_nonneg (by linarith) j) (pow_nonneg ht₁0 _)
    calc ((1 : ℝ) / 2) ^ 49
        = t₂ ^ 0 * ((1 : ℝ) / 2) ^ (49 - 0) := by simp
      _ ≤ t₂ ^ 0 * t₁ ^ (49 - 0) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht₁_half 49) (by simp)
      _ ≤ ∑ j ∈ Finset.range 50, t₂ ^ j * t₁ ^ (49 - j) := Finset.single_le_sum hnonneg hmem
  have hmul_le : ((1 : ℝ) / 2) ^ 49 * (t₂ - t₁) ≤ ε := by
    calc ((1 : ℝ) / 2) ^ 49 * (t₂ - t₁)
        ≤ (∑ j ∈ Finset.range 50, t₂ ^ j * t₁ ^ (49 - j)) * (t₂ - t₁) :=
          mul_le_mul_of_nonneg_right hsum_lo (by linarith)
      _ = t₂ ^ 50 - t₁ ^ 50 := hfac.symm
      _ ≤ ε := hpow_diff
  calc t₂ - t₁ = (2 : ℝ) ^ 49 * (((1 : ℝ) / 2) ^ 49 * (t₂ - t₁)) := by ring
    _ ≤ (2 : ℝ) ^ 49 * ε := mul_le_mul_of_nonneg_left hmul_le (by positivity)

/-! ### Branch Cardinality Bound (`branch_card_bound`) on `[R⁴⁹⁰, 2 R⁴⁹⁰]` -/

/-- Universal threshold `R_d6` making `(R : ℝ)` dominate `d6UpperConst 50`, `d6LipConst 50`,
and `(d6WronskConst 50)⁻¹`. -/
private noncomputable def rThresholdD6 : ℕ :=
  Nat.ceil (d6UpperConst 50) + Nat.ceil (d6LipConst 50) +
    Nat.ceil ((d6WronskConst 50)⁻¹) + 2 ^ 90

private lemma rThresholdD6_ge_pow90 : 2 ^ 90 ≤ rThresholdD6 :=
  Nat.le_add_left (2 ^ 90) _

private lemma ceil_d6Upper_le_rThresholdD6 : Nat.ceil (d6UpperConst 50) ≤ rThresholdD6 := by
  unfold rThresholdD6
  exact le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)

private lemma ceil_d6Lip_le_rThresholdD6 : Nat.ceil (d6LipConst 50) ≤ rThresholdD6 := by
  unfold rThresholdD6
  exact le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)

private lemma ceil_d6WronskInv_le_rThresholdD6 :
    Nat.ceil ((d6WronskConst 50)⁻¹) ≤ rThresholdD6 := by
  unfold rThresholdD6
  exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

/-- Universal polynomial constant `K_branch` bounding bad `m` per `c` on one symmetric branch. -/
private def branchBadConst : ℕ :=
  2 * (2 ^ 75) + 30

set_option maxHeartbeats 800000 in
/-- On a single symmetric Fermat branch (`u : ℕ → ℤ`, `v : ℕ → ℤ`, `x : ℕ → ℤ` satisfying
`x m ^ 50 = u m ^ 50 + v m ^ 50 - c` with `(u m / x m)^50 ≤ 3 / 4`), for every `R ≥ max rThresholdD6 (c.natAbs + 4)`,
a subset `S ⊆ Icc (R^490) (2 * R^490)` on which `m ↦ (u m / x m, v m / x m)` uniquely determines `m`
has cardinality `S.card ≤ branchBadConst * R ^ 489`. -/
private lemma single_branch_card_le {c : ℤ} (_hc0 : c ≠ 0) {R : ℕ}
    (hR_d6 : rThresholdD6 ≤ R) (hR_c : c.natAbs + 4 ≤ R)
    (S : Finset ℕ) (x u v : ℕ → ℤ)
    (_hS_sub : ∀ m ∈ S, R ^ 490 ≤ m ∧ m ≤ 2 * R ^ 490)
    (hx_bounds : ∀ m ∈ S, (R : ℤ) ^ 490 < x m ∧ x m ≤ 9 * (R : ℤ) ^ 500)
    (hu_bounds : ∀ m ∈ S, (R : ℤ) ^ 480 ≤ u m ∧ u m < x m)
    (hv_bounds : ∀ m ∈ S, (R : ℤ) ^ 480 ≤ v m ∧ v m < x m)
    (huv_min : ∀ m ∈ S, u m ≤ 2 * (R : ℤ) ^ 490 ∨ v m ≤ 2 * (R : ℤ) ^ 490)
    (heq50 : ∀ m ∈ S, (x m) ^ 50 = (u m) ^ 50 + (v m) ^ 50 - c)
    (ht_34 : ∀ m ∈ S, ((u m : ℝ) / (x m : ℝ)) ^ 50 ≤ 3 / 4)
    (hratio_inj : ∀ m₁ ∈ S, ∀ m₂ ∈ S,
      (u m₁ : ℝ) / (x m₁ : ℝ) = (u m₂ : ℝ) / (x m₂ : ℝ) →
      (v m₁ : ℝ) / (x m₁ : ℝ) = (v m₂ : ℝ) / (x m₂ : ℝ) → m₁ = m₂) :
    S.card ≤ branchBadConst * R ^ 489 := by
  have hR_pow90 : 2 ^ 90 ≤ R := le_trans rThresholdD6_ge_pow90 hR_d6
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have : 1 ≤ R := le_trans (by norm_num) hR_pow90
    exact_mod_cast this
  have hR_ge2 : (2 : ℝ) ≤ (R : ℝ) := by
    have : 2 ≤ R := le_trans (by norm_num) hR_pow90
    exact_mod_cast this
  have hR_pow90_r : (2 : ℝ) ^ 90 ≤ (R : ℝ) := by exact_mod_cast hR_pow90
  let t : ℕ → ℝ := fun m => (u m : ℝ) / (x m : ℝ)
  let s : ℕ → ℝ := fun m => (v m : ℝ) / (x m : ℝ)
  let X_hi : ℝ := 9 * (R : ℝ) ^ 500
  let gap : ℝ := 1 / (81 * (R : ℝ) ^ 1000)
  let η : ℝ := ((2 : ℝ) ^ 49 * (R : ℝ)) / (R : ℝ) ^ 24500
  have hgap_eq : gap = 1 / X_hi ^ 2 := by dsimp [gap, X_hi]; ring
  have hgap_pos : 0 < gap := by dsimp [gap]; positivity
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hc_abs_r : |(c : ℝ)| ≤ (R : ℝ) := by
    have h1 : c.natAbs ≤ R := by omega
    have h2 : ((c.natAbs : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast h1
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  -- Pointwise bounds for `m ∈ S`
  have hx_pos : ∀ m ∈ S, 1 ≤ x m := by
    intro m hm
    have h1 := (hx_bounds m hm).1
    have : (1 : ℤ) ≤ (R : ℤ) ^ 490 := one_le_pow₀ (by omega)
    omega
  have hx_r_pos : ∀ m ∈ S, (0 : ℝ) < (x m : ℝ) :=
    fun m hm => lt_of_lt_of_le zero_lt_one (by exact_mod_cast hx_pos m hm)
  have hx_r_hi : ∀ m ∈ S, (x m : ℝ) ≤ X_hi := by
    intro m hm
    dsimp [X_hi]
    exact_mod_cast (hx_bounds m hm).2
  have ht_bounds : ∀ m ∈ S, (1 : ℝ) / (9 * (R : ℝ) ^ 20) ≤ t m ∧ t m ≤ 1 := by
    intro m hm
    have hxp := hx_r_pos m hm
    have hu_lo : (R : ℝ) ^ 480 ≤ (u m : ℝ) := by exact_mod_cast (hu_bounds m hm).1
    have hu_hi : (u m : ℝ) ≤ (x m : ℝ) := le_of_lt (by exact_mod_cast (hu_bounds m hm).2)
    have hx_hi_m := hx_r_hi m hm
    refine ⟨?_, (div_le_one hxp).mpr hu_hi⟩
    dsimp [t]
    calc (1 : ℝ) / (9 * (R : ℝ) ^ 20)
        = (R : ℝ) ^ 480 / (9 * (R : ℝ) ^ 500) := by field_simp [ne_of_gt hR_pos]
      _ ≤ (u m : ℝ) / (9 * (R : ℝ) ^ 500) :=
          div_le_div_of_nonneg_right hu_lo (by positivity)
      _ ≤ (u m : ℝ) / (x m : ℝ) :=
          div_le_div_of_nonneg_left (le_trans (by positivity) hu_lo) hxp hx_hi_m
  have hs_nonneg : ∀ m ∈ S, 0 ≤ s m := by
    intro m hm
    dsimp [s]
    have hv0 : (0 : ℝ) ≤ (v m : ℝ) :=
      le_trans (by positivity) (show (R : ℝ) ^ 480 ≤ (v m : ℝ) by exact_mod_cast (hv_bounds m hm).1)
    exact div_nonneg hv0 (le_of_lt (hx_r_pos m hm))
  have herr_m : ∀ m ∈ S, |s m - fermatS 50 (t m)| ≤ η := by
    intro m hm
    have hxp := hx_r_pos m hm
    have hx_lo_r : (R : ℝ) ^ 490 ≤ (x m : ℝ) :=
      le_of_lt (by exact_mod_cast (hx_bounds m hm).1)
    have hpow_eq : (s m) ^ 50 - (1 - (t m) ^ 50) = (c : ℝ) / (x m : ℝ) ^ 50 := by
      dsimp [s, t]
      rw [div_pow, div_pow]
      have hx50_ne : (x m : ℝ) ^ 50 ≠ 0 := pow_ne_zero 50 (ne_of_gt hxp)
      field_simp [hx50_ne]
      have heq_r : ((x m : ℝ) ^ 50) = (u m : ℝ) ^ 50 + (v m : ℝ) ^ 50 - (c : ℝ) := by
        exact_mod_cast heq50 m hm
      linarith
    have herr50 : |(s m) ^ 50 - (1 - (t m) ^ 50)| ≤ (R : ℝ) / (R : ℝ) ^ 24500 := by
      rw [hpow_eq, abs_div, abs_of_pos (pow_pos hxp 50)]
      have hx50_lo : (R : ℝ) ^ 24500 ≤ (x m : ℝ) ^ 50 := by
        calc (R : ℝ) ^ 24500 = ((R : ℝ) ^ 490) ^ 50 := by ring
          _ ≤ (x m : ℝ) ^ 50 := pow_le_pow_left₀ (by positivity) hx_lo_r 50
      calc |(c : ℝ)| / (x m : ℝ) ^ 50
          ≤ (R : ℝ) / (x m : ℝ) ^ 50 :=
            div_le_div_of_nonneg_right hc_abs_r (le_of_lt (pow_pos hxp 50))
        _ ≤ (R : ℝ) / (R : ℝ) ^ 24500 :=
            div_le_div_of_nonneg_left (le_of_lt hR_pos) (by positivity) hx50_lo
    have herr_18 : (R : ℝ) / (R : ℝ) ^ 24500 ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      calc (R : ℝ) * 8 ≤ (R : ℝ) * (R : ℝ) ^ 24499 := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hR_pos)
            calc (8 : ℝ) = 2 ^ 3 := by norm_num
              _ ≤ (R : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hR_ge2 3
              _ ≤ (R : ℝ) ^ 24499 := pow_le_pow_right₀ (by linarith) (by omega)
        _ = 1 * (R : ℝ) ^ 24500 := by ring
    have hsub := abs_sub_fermatS_le (d := 50) (by omega)
      (le_trans (by positivity) (ht_bounds m hm).1) (ht_34 m hm) (hs_nonneg m hm)
      herr50 herr_18
    simpa [η, mul_div_assoc] using hsub
  have hη_small : 2 * η < gap := by
    dsimp [η, gap]
    rw [show 2 * ((2 : ℝ) ^ 49 * (R : ℝ) / (R : ℝ) ^ 24500) =
        ((2 : ℝ) ^ 50 * (R : ℝ)) / (R : ℝ) ^ 24500 by ring]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    calc (2 : ℝ) ^ 50 * (R : ℝ) * (81 * (R : ℝ) ^ 1000)
        = (81 * (2 : ℝ) ^ 50) * (R : ℝ) ^ 1001 := by ring
      _ < (2 : ℝ) ^ 90 * (R : ℝ) ^ 1001 := by
          refine mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ ≤ (R : ℝ) * (R : ℝ) ^ 1001 :=
          mul_le_mul_of_nonneg_right hR_pow90_r (by positivity)
      _ ≤ (R : ℝ) ^ 1 * (R : ℝ) ^ 24499 := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith) (by omega)) (le_of_lt hR_pos)
      _ = 1 * (R : ℝ) ^ 24500 := by ring
  -- Injectivity and `gap`-separation of `t` on `S`
  have ht_inj : ∀ m₁ ∈ S, ∀ m₂ ∈ S, t m₁ = t m₂ → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ ht_eq
    have hs_eq : s m₁ = s m₂ := by
      by_contra hne_s
      have hs_gap := rat_ratio_gap (hx_pos m₁ hm₁) (hx_pos m₂ hm₂)
        (hx_r_hi m₁ hm₁) (hx_r_hi m₂ hm₂) hne_s
      rw [← hgap_eq] at hs_gap
      have h1 := herr_m m₁ hm₁
      have h2 := herr_m m₂ hm₂
      rw [ht_eq] at h1
      have htri : |s m₁ - s m₂| ≤ |s m₁ - fermatS 50 (t m₂)| + |s m₂ - fermatS 50 (t m₂)| := by
        have := abs_add_le (s m₁ - fermatS 50 (t m₂)) (fermatS 50 (t m₂) - s m₂)
        rw [sub_add_sub_cancel, abs_sub_comm (fermatS 50 (t m₂)) (s m₂)] at this
        exact this
      change gap ≤ |s m₁ - s m₂| at hs_gap
      linarith
    exact hratio_inj m₁ hm₁ m₂ hm₂ ht_eq hs_eq
  have ht_gap : ∀ m₁ ∈ S, ∀ m₂ ∈ S, t m₁ < t m₂ → gap ≤ t m₂ - t m₁ := by
    intro m₁ hm₁ m₂ hm₂ hlt
    have hg := rat_ratio_gap (hx_pos m₁ hm₁) (hx_pos m₂ hm₂)
      (hx_r_hi m₁ hm₁) (hx_r_hi m₂ hm₂) (ne_of_lt hlt)
    rw [← hgap_eq, abs_sub_comm, abs_of_pos (by linarith)] at hg
    exact hg
  -- Partition `S` into `S₁` (Collar 1: `t m ≤ 1 / R`), `S₂` (Collar 2: `t m > 1 / R ∧ |1 - 2 (t m)^50| ≤ 1 / R`),
  -- and `S₃` (Main Bulk: `t m > 1 / R ∧ |1 - 2 (t m)^50| > 1 / R`).
  classical
  let S₁ : Finset ℕ := S.filter (fun m => t m ≤ 1 / (R : ℝ))
  let S₂ : Finset ℕ := S.filter (fun m => 1 / (R : ℝ) < t m ∧ |1 - 2 * (t m) ^ 50| ≤ 1 / (R : ℝ))
  let S₃ : Finset ℕ := S.filter (fun m => 1 / (R : ℝ) < t m ∧ 1 / (R : ℝ) < |1 - 2 * (t m) ^ 50|)
  have hS_cover : S.card ≤ S₁.card + S₂.card + S₃.card := by
    have hsub : S ⊆ (S₁ ∪ S₂) ∪ S₃ := by
      intro m hm
      simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂, S₃]
      by_cases h1 : t m ≤ 1 / (R : ℝ)
      · exact Or.inl (Or.inl ⟨hm, h1⟩)
      · push Not at h1
        by_cases h2 : |1 - 2 * (t m) ^ 50| ≤ 1 / (R : ℝ)
        · exact Or.inl (Or.inr ⟨hm, h1, h2⟩)
        · push Not at h2
          exact Or.inr ⟨hm, h1, h2⟩
    calc S.card ≤ ((S₁ ∪ S₂) ∪ S₃).card := Finset.card_le_card hsub
      _ ≤ (S₁ ∪ S₂).card + S₃.card := Finset.card_union_le _ _
      _ ≤ S₁.card + S₂.card + S₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _

  -- === Bound 1: `S₁.card ≤ 2 * (R ^ 487 + 1)` via `D₃` with `N₁ = R ^ 488` ===
  have hS₁_card : S₁.card ≤ 2 * (R ^ 487 + 1) := by
    let N₁ : ℕ := R ^ 488
    have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by dsimp [N₁]; positivity
    let bin₁ : ℕ → ℕ := fun m => Nat.floor (t m * (N₁ : ℝ))
    rw [← Finset.card_range (R ^ 487 + 1)]
    refine card_le_mul_of_fiber_bound S₁ (Finset.range (R ^ 487 + 1)) bin₁ 2 ?_ ?_
    · intro m hm
      have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
      have ht_hi : t m ≤ 1 / (R : ℝ) := (Finset.mem_filter.mp hm).2
      have ht0 : 0 ≤ t m := le_trans (by positivity) (ht_bounds m hmS).1
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have hmul : t m * (N₁ : ℝ) ≤ ((R ^ 487 : ℕ) : ℝ) := by
        dsimp [N₁]
        push_cast
        calc t m * (R : ℝ) ^ 488 ≤ (1 / (R : ℝ)) * (R : ℝ) ^ 488 :=
              mul_le_mul_of_nonneg_right ht_hi (by positivity)
          _ = (R : ℝ) ^ 487 := by field_simp [ne_of_gt hR_pos]
      exact Nat.floor_le_of_le hmul
    · intro b _
      by_contra! hgt
      let F := S₁.filter (fun m => bin₁ m = b)
      have hinjF : ∀ a ∈ F, ∀ b' ∈ F, t a = t b' → a = b' :=
        fun a ha b' hb' => ht_inj a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
          b' (Finset.mem_filter.mp (Finset.mem_filter.mp hb').1).1
      obtain ⟨g, hg_mem, hg_mono⟩ :=
        exists_strictMono_fin_of_injOn 3 F t hinjF (Nat.succ_le_of_lt hgt)
      have hgS₁ : ∀ i, g i ∈ S₁ := fun i => (Finset.mem_filter.mp (hg_mem i)).1
      have hgS : ∀ i, g i ∈ S := fun i => (Finset.mem_filter.mp (hgS₁ i)).1
      have hg_bin : ∀ i, bin₁ (g i) = b := fun i => (Finset.mem_filter.mp (hg_mem i)).2
      let δ₁ : ℝ := 1 / (N₁ : ℝ)
      let t₀ : ℝ := t (g 0)
      have ht₀_lo : (1 : ℝ) / (9 * (R : ℝ) ^ 20) ≤ t₀ := (ht_bounds (g 0) (hgS 0)).1
      have ht₀_hi : t₀ ≤ 1 / (R : ℝ) := (Finset.mem_filter.mp (hgS₁ 0)).2
      have ht2_span : t (g 2) ≤ t₀ + δ₁ := by
        have h1 : (b : ℝ) ≤ t (g 0) * (N₁ : ℝ) := by
          rw [← hg_bin 0]
          exact Nat.floor_le (mul_nonneg (le_trans (by positivity) ht₀_lo) (le_of_lt hN₁_pos))
        have h2 : t (g 2) * (N₁ : ℝ) < (b : ℝ) + 1 := by
          rw [← hg_bin 2]
          exact Nat.lt_floor_add_one _
        have h3 : (t (g 2) - t₀) * (N₁ : ℝ) < 1 := by dsimp [t₀]; linarith
        have h4 : t (g 2) - t₀ < 1 / (N₁ : ℝ) := (lt_div_iff₀ hN₁_pos).mpr h3
        dsimp [δ₁]; linarith
      -- Apply `no_three_points_in_d3_box`
      refine no_three_points_in_d3_box (d := 50) (by omega)
        (fun i => x (g i)) (fun i => u (g i)) (fun i => v (g i))
        (X_hi := X_hi) (t₀ := t₀) (δ := δ₁) (gap := gap) (η := η)
        (fun i => hx_pos (g i) (hgS i))
        (fun i => hx_r_hi (g i) (hgS i))
        (lt_of_lt_of_le (by positivity) ht₀_lo)
        (by dsimp [δ₁]; positivity) hgap_pos (le_of_lt hη_pos)
        (le_refl _)
        (ht_gap (g 0) (hgS 0) (g 1) (hgS 1) (hg_mono 0 1 (by decide)))
        (ht_gap (g 1) (hgS 1) (g 2) (hgS 2) (hg_mono 1 2 (by decide)))
        ht2_span (ht_34 (g 2) (hgS 2))
        (fun i => herr_m (g i) (hgS i)) ?_ ?_
      · -- `h_lower`: `2 * η < (49 / 4) * gap^2 * t₀^48`
        dsimp [η, gap]
        have ht₀48 : ((1 : ℝ) / (9 * (R : ℝ) ^ 20)) ^ 48 ≤ t₀ ^ 48 :=
          pow_le_pow_left₀ (by positivity) ht₀_lo 48
        calc 2 * ((2 : ℝ) ^ 49 * (R : ℝ) / (R : ℝ) ^ 24500)
            = (2 : ℝ) ^ 50 / (R : ℝ) ^ 24499 := by field_simp [ne_of_gt hR_pos]
          _ < 1 / (((2 : ℝ) ^ 200) ^ 2 * (R : ℝ) ^ 2960) := by
              rw [div_lt_div_iff₀ (by positivity) (by positivity)]
              calc (2 : ℝ) ^ 50 * (((2 : ℝ) ^ 200) ^ 2 * (R : ℝ) ^ 2960)
                  = ((2 : ℝ) ^ 90) ^ 5 * (R : ℝ) ^ 2960 := by ring
                _ ≤ (R : ℝ) ^ 5 * (R : ℝ) ^ 2960 :=
                    mul_le_mul_of_nonneg_right
                      (pow_le_pow_left₀ (by positivity) hR_pow90_r 5) (by positivity)
                _ = (R : ℝ) ^ 2965 := by ring
                _ < 1 * (R : ℝ) ^ 24499 := by
                    rw [one_mul]
                    exact pow_lt_pow_right₀ (by linarith) (by decide)
          _ ≤ (((50 - 1 : ℕ) : ℝ) / 4) * (1 / (81 * (R : ℝ) ^ 1000)) ^ 2 *
                ((1 : ℝ) / (9 * (R : ℝ) ^ 20)) ^ 48 := by
              rw [div_le_iff₀ (by positivity)]
              have hconst : (4 : ℝ) * (81 ^ 2 * 9 ^ 48) ≤ 49 * ((2 : ℝ) ^ 200) ^ 2 := by norm_num
              calc (1 : ℝ) ≤ (49 * ((2 : ℝ) ^ 200) ^ 2) / (4 * (81 ^ 2 * 9 ^ 48)) :=
                    (one_le_div (by norm_num)).mpr hconst
                _ = (((50 - 1 : ℕ) : ℝ) / 4) * (1 / (81 * (R : ℝ) ^ 1000)) ^ 2 *
                      ((1 : ℝ) / (9 * (R : ℝ) ^ 20)) ^ 48 *
                      (((2 : ℝ) ^ 200) ^ 2 * (R : ℝ) ^ 2960) := by
                    push_cast; field_simp [ne_of_gt hR_pos]
          _ ≤ (((50 - 1 : ℕ) : ℝ) / 4) * (1 / (81 * (R : ℝ) ^ 1000)) ^ 2 * t₀ ^ 48 :=
              mul_le_mul_of_nonneg_left ht₀48 (by positivity)
      · -- `h_upper`: `X_hi^3 * (8 * 50 * (t₀ + δ₁)^48 * δ₁^3 + 2 * η * δ₁) < 1`
        have hδ₁_le : δ₁ ≤ 1 / (R : ℝ) := by
          dsimp [δ₁, N₁]; push_cast
          exact one_div_le_one_div_of_le hR_pos
            (by calc (R : ℝ) = (R : ℝ) ^ 1 := (pow_one _).symm
                  _ ≤ (R : ℝ) ^ 488 := pow_le_pow_right₀ (by linarith) (by decide))
        have hsum48 : (t₀ + δ₁) ^ 48 ≤ (2 / (R : ℝ)) ^ 48 :=
          pow_le_pow_left₀
            (add_nonneg (le_trans (by positivity) ht₀_lo) (by dsimp [δ₁]; positivity))
            (by calc t₀ + δ₁ ≤ 1 / (R : ℝ) + 1 / (R : ℝ) := add_le_add ht₀_hi hδ₁_le
                  _ = 2 / (R : ℝ) := by ring) 48
        have hterm1 : X_hi ^ 3 * (8 * (50 : ℝ) * (t₀ + δ₁) ^ 48 * δ₁ ^ 3) < 1 / 2 := by
          calc X_hi ^ 3 * (8 * (50 : ℝ) * (t₀ + δ₁) ^ 48 * δ₁ ^ 3)
              ≤ X_hi ^ 3 * (8 * (50 : ℝ) * (2 / (R : ℝ)) ^ 48 * δ₁ ^ 3) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsum48 (by norm_num)) (by positivity)
            _ = (729 * 400 * (2 : ℝ) ^ 48) / (R : ℝ) ^ 12 := by
                dsimp [X_hi, δ₁, N₁]; push_cast
                field_simp [ne_of_gt hR_pos]; ring
            _ < 1 / 2 := by
                rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
                calc (729 * 400 * (2 : ℝ) ^ 48) * 2 < (2 : ℝ) ^ 90 := by norm_num
                  _ ≤ (R : ℝ) ^ 1 := by rw [pow_one]; exact hR_pow90_r
                  _ ≤ 1 * (R : ℝ) ^ 12 := by
                      rw [one_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)
        have hterm2 : X_hi ^ 3 * (2 * η * δ₁) < 1 / 2 := by
          dsimp [X_hi, η, δ₁, N₁]; push_cast
          have hsimp : (9 * (R : ℝ) ^ 500) ^ 3 *
              (2 * ((2 : ℝ) ^ 49 * (R : ℝ) / (R : ℝ) ^ 24500) * (1 / (R : ℝ) ^ 488)) =
              (729 * (2 : ℝ) ^ 50) / (R : ℝ) ^ 23487 := by
            field_simp [ne_of_gt hR_pos]; ring
          rw [hsimp, div_lt_div_iff₀ (by positivity) (by norm_num)]
          calc (729 * (2 : ℝ) ^ 50) * 2 < (2 : ℝ) ^ 90 := by norm_num
            _ ≤ (R : ℝ) ^ 1 := by rw [pow_one]; exact hR_pow90_r
            _ ≤ 1 * (R : ℝ) ^ 23487 := by
                rw [one_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)
        rw [show (50 - 2 : ℕ) = 48 by decide, Nat.cast_ofNat, mul_add]
        linarith

  -- === Bound 2: `S₂.card ≤ 2 * (2 ^ 74 * R ^ 489 + 1)` via `D₃` with `N₂ = 2 ^ 25 * R ^ 490` ===
  have hS₂_card : S₂.card ≤ 2 * (2 ^ 74 * R ^ 489 + 1) := by
    rcases S₂.eq_empty_or_nonempty with hS₂_emp | hS₂_ne
    · simp [hS₂_emp]
    · let T₂ : Finset ℝ := S₂.image t
      have hT₂_ne : T₂.Nonempty := hS₂_ne.image t
      let tmin : ℝ := T₂.min' hT₂_ne
      obtain ⟨m_min, hm_min_S₂, hm_min_eq⟩ := Finset.mem_image.mp (T₂.min'_mem hT₂_ne)
      have hm_min_S : m_min ∈ S := (Finset.mem_filter.mp hm_min_S₂).1
      have htmin_0 : 0 ≤ tmin := by
        change 0 ≤ T₂.min' hT₂_ne
        rw [← hm_min_eq]
        have hden : (0 : ℝ) < 9 * (R : ℝ) ^ 20 := mul_pos (by norm_num) (pow_pos hR_pos 20)
        exact le_trans (div_nonneg zero_le_one (le_of_lt hden)) (ht_bounds m_min hm_min_S).1
      have hm_min_c : |1 - 2 * tmin ^ 50| ≤ 1 / (R : ℝ) := by
        change |1 - 2 * (T₂.min' hT₂_ne) ^ 50| ≤ 1 / (R : ℝ)
        rw [← hm_min_eq]
        exact (Finset.mem_filter.mp hm_min_S₂).2.2
      have h1R_le_14 : 1 / (R : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hR_pos (by norm_num)]
        have : (4 : ℝ) ≤ (2 : ℝ) ^ 90 := by norm_num
        linarith
      -- Tighter `x m ≤ 4 * R ^ 490` on `S₂` (since both `t m ≥ 1 / 2` and `s m ≥ 1 / 2`)
      have hx_S₂_hi : ∀ m ∈ S₂, (x m : ℝ) ≤ 4 * (R : ℝ) ^ 490 := by
        intro m hm
        have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
        have hxp := hx_r_pos m hmS
        have htm_le : tmin ≤ t m := T₂.min'_le (t m) (Finset.mem_image_of_mem t hm)
        have htm_half : (1 : ℝ) / 2 ≤ t m := by
          have := (collar2_lower_and_span htmin_0
            htm_le h1R_le_14 hm_min_c (Finset.mem_filter.mp hm).2.2).1
          linarith
        have hsm_half : (1 : ℝ) / 2 ≤ s m := by
          by_contra! hlt
          have hs50_lt : (s m) ^ 50 < ((1 : ℝ) / 2) ^ 50 :=
            pow_lt_pow_left₀ hlt (hs_nonneg m hmS) (by decide)
          have hpow_eq : (s m) ^ 50 = 1 - (t m) ^ 50 + (c : ℝ) / (x m : ℝ) ^ 50 := by
            dsimp [s, t]
            rw [div_pow, div_pow]
            have hx50_ne : (x m : ℝ) ^ 50 ≠ 0 := pow_ne_zero 50 (ne_of_gt hxp)
            field_simp [hx50_ne]
            have heq_r : ((x m : ℝ) ^ 50) = (u m : ℝ) ^ 50 + (v m : ℝ) ^ 50 - (c : ℝ) := by
              exact_mod_cast heq50 m hmS
            linarith
          have ht50_hi : (t m) ^ 50 ≤ 5 / 8 := by
            have hc := abs_le.mp (Finset.mem_filter.mp hm).2.2
            linarith
          have hcx_lo : -(1 / 8 : ℝ) ≤ (c : ℝ) / (x m : ℝ) ^ 50 := by
            have : |(c : ℝ) / (x m : ℝ) ^ 50| ≤ 1 / 8 := by
              rw [abs_div, abs_of_pos (pow_pos hxp 50)]
              have hx_lo_r : (R : ℝ) ^ 490 ≤ (x m : ℝ) :=
                le_of_lt (by exact_mod_cast (hx_bounds m hmS).1)
              have hx50_lo : (R : ℝ) ^ 24500 ≤ (x m : ℝ) ^ 50 := by
                calc (R : ℝ) ^ 24500 = ((R : ℝ) ^ 490) ^ 50 := by ring
                  _ ≤ (x m : ℝ) ^ 50 := pow_le_pow_left₀ (by positivity) hx_lo_r 50
              calc |(c : ℝ)| / (x m : ℝ) ^ 50
                  ≤ (R : ℝ) / (R : ℝ) ^ 24500 :=
                    le_trans (div_le_div_of_nonneg_right hc_abs_r (by positivity))
                      (div_le_div_of_nonneg_left (le_of_lt hR_pos) (by positivity) hx50_lo)
                _ ≤ 1 / 8 := by
                    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                    calc (R : ℝ) * 8 ≤ (R : ℝ) * (R : ℝ) ^ 24499 :=
                          mul_le_mul_of_nonneg_left
                            (le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ 90)
                              (le_trans hR_pow90_r
                                (by calc (R : ℝ) = (R : ℝ) ^ 1 := (pow_one _).symm
                                      _ ≤ (R : ℝ) ^ 24499 :=
                                        pow_le_pow_right₀ (by linarith) (by decide))))
                            (le_of_lt hR_pos)
                      _ = 1 * (R : ℝ) ^ 24500 := by ring
            linarith [abs_le.mp this]
          have : ((1 : ℝ) / 2) ^ 50 < (1 : ℝ) / 4 := by norm_num
          linarith
        rcases huv_min m hmS with hu_sm | hv_sm
        · have hu_r : (u m : ℝ) ≤ 2 * (R : ℝ) ^ 490 := by exact_mod_cast hu_sm
          have h1 : (1 / 2 : ℝ) * (x m : ℝ) ≤ (u m : ℝ) := (le_div_iff₀ hxp).mp htm_half
          linarith
        · have hv_r : (v m : ℝ) ≤ 2 * (R : ℝ) ^ 490 := by exact_mod_cast hv_sm
          have h1 : (1 / 2 : ℝ) * (x m : ℝ) ≤ (v m : ℝ) := (le_div_iff₀ hxp).mp hsm_half
          linarith
      let N₂ : ℕ := 2 ^ 25 * R ^ 490
      have hN₂_cast : (N₂ : ℝ) = (2 : ℝ) ^ 25 * (R : ℝ) ^ 490 := by
        dsimp [N₂]; push_cast; norm_num
      have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := by rw [hN₂_cast]; positivity
      let bin₂ : ℕ → ℕ := fun m => Nat.floor ((t m - tmin) * (N₂ : ℝ))
      rw [← Finset.card_range (2 ^ 74 * R ^ 489 + 1)]
      refine card_le_mul_of_fiber_bound S₂ (Finset.range (2 ^ 74 * R ^ 489 + 1)) bin₂ 2 ?_ ?_
      · intro m hm
        have htm_le : tmin ≤ t m := T₂.min'_le (t m) (Finset.mem_image_of_mem t hm)
        have hspan := (collar2_lower_and_span htmin_0
          htm_le h1R_le_14 hm_min_c (Finset.mem_filter.mp hm).2.2).2
        rw [Finset.mem_range, Nat.lt_succ_iff]
        apply Nat.floor_le_of_le
        rw [hN₂_cast]
        have h74_cast : ((2 ^ 74 * R ^ 489 : ℕ) : ℝ) = (2 : ℝ) ^ 74 * (R : ℝ) ^ 489 := by
          push_cast; norm_num
        rw [h74_cast]
        calc (t m - tmin) * ((2 : ℝ) ^ 25 * (R : ℝ) ^ 490)
            ≤ ((2 : ℝ) ^ 49 * (1 / (R : ℝ))) * ((2 : ℝ) ^ 25 * (R : ℝ) ^ 490) :=
              mul_le_mul_of_nonneg_right hspan (by positivity)
          _ = (2 : ℝ) ^ 74 * (R : ℝ) ^ 489 := by field_simp [ne_of_gt hR_pos]
      · intro b _
        by_contra! hgt
        let F := S₂.filter (fun m => bin₂ m = b)
        have hinjF : ∀ a ∈ F, ∀ b' ∈ F, t a = t b' → a = b' :=
          fun a ha b' hb' => ht_inj a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
            b' (Finset.mem_filter.mp (Finset.mem_filter.mp hb').1).1
        obtain ⟨g, hg_mem, hg_mono⟩ :=
          exists_strictMono_fin_of_injOn 3 F t hinjF (Nat.succ_le_of_lt hgt)
        have hgS₂ : ∀ i, g i ∈ S₂ := fun i => (Finset.mem_filter.mp (hg_mem i)).1
        have hgS : ∀ i, g i ∈ S := fun i => (Finset.mem_filter.mp (hgS₂ i)).1
        have hg_bin : ∀ i, bin₂ (g i) = b := fun i => (Finset.mem_filter.mp (hg_mem i)).2
        let δ₂ : ℝ := 1 / (N₂ : ℝ)
        let t₀ : ℝ := t (g 0)
        have ht₀_half : (1 : ℝ) / 2 ≤ t₀ := by
          have htm_le : tmin ≤ t₀ := T₂.min'_le t₀ (Finset.mem_image_of_mem t (hgS₂ 0))
          have h := (collar2_lower_and_span htmin_0
            htm_le h1R_le_14 hm_min_c (Finset.mem_filter.mp (hgS₂ 0)).2.2).1
          linarith
        have ht2_span : t (g 2) ≤ t₀ + δ₂ := by
          have h0_ge : tmin ≤ t (g 0) := T₂.min'_le _ (Finset.mem_image_of_mem t (hgS₂ 0))
          have h1 : (b : ℝ) ≤ (t (g 0) - tmin) * (N₂ : ℝ) := by
            rw [← hg_bin 0]; exact Nat.floor_le (mul_nonneg (by linarith) (le_of_lt hN₂_pos))
          have h2 : (t (g 2) - tmin) * (N₂ : ℝ) < (b : ℝ) + 1 := by
            rw [← hg_bin 2]; exact Nat.lt_floor_add_one _
          have h3 : (t (g 2) - t₀) * (N₂ : ℝ) < 1 := by dsimp [t₀]; linarith
          have h4 : t (g 2) - t₀ < 1 / (N₂ : ℝ) := (lt_div_iff₀ hN₂_pos).mpr h3
          dsimp [δ₂]; linarith
        refine no_three_points_in_d3_box (d := 50) (by decide)
          (fun i => x (g i)) (fun i => u (g i)) (fun i => v (g i))
          (X_hi := 4 * (R : ℝ) ^ 490) (t₀ := t₀) (δ := δ₂) (gap := gap) (η := η)
          (fun i => hx_pos (g i) (hgS i))
          (fun i => hx_S₂_hi (g i) (hgS₂ i))
          (by linarith)
          (by dsimp [δ₂]; positivity) hgap_pos (le_of_lt hη_pos)
          (le_refl _)
          (ht_gap (g 0) (hgS 0) (g 1) (hgS 1) (hg_mono 0 1 (by decide)))
          (ht_gap (g 1) (hgS 1) (g 2) (hgS 2) (hg_mono 1 2 (by decide)))
          ht2_span (ht_34 (g 2) (hgS 2))
          (fun i => herr_m (g i) (hgS i)) ?_ ?_
        · -- `h_lower`: `2 * η < (49 / 4) * gap^2 * t₀^48` (`t₀ ≥ 1 / 2`)
          dsimp [η, gap]
          have ht₀48 : ((1 : ℝ) / 2) ^ 48 ≤ t₀ ^ 48 :=
            pow_le_pow_left₀ (by norm_num) ht₀_half 48
          calc 2 * ((2 : ℝ) ^ 49 * (R : ℝ) / (R : ℝ) ^ 24500)
              = (2 : ℝ) ^ 50 / (R : ℝ) ^ 24499 := by field_simp [ne_of_gt hR_pos]
            _ < (49 / 4) * (1 / (81 * (R : ℝ) ^ 1000)) ^ 2 * ((1 : ℝ) / 2) ^ 48 := by
                have hsimp : (49 / 4 : ℝ) * (1 / (81 * (R : ℝ) ^ 1000)) ^ 2 * ((1 : ℝ) / 2) ^ 48 =
                    49 / ((4 * 81 ^ 2 * (2 : ℝ) ^ 48) * (R : ℝ) ^ 2000) := by
                  field_simp [ne_of_gt hR_pos]
                rw [hsimp, div_lt_div_iff₀ (by positivity) (by positivity)]
                calc (2 : ℝ) ^ 50 * ((4 * 81 ^ 2 * (2 : ℝ) ^ 48) * (R : ℝ) ^ 2000)
                    = ((2 : ℝ) ^ 50 * (4 * 81 ^ 2 * (2 : ℝ) ^ 48)) * (R : ℝ) ^ 2000 := by ring
                  _ < ((2 : ℝ) ^ 90) ^ 2 * (R : ℝ) ^ 2000 :=
                      mul_lt_mul_of_pos_right (by norm_num) (pow_pos hR_pos 2000)
                  _ ≤ (R : ℝ) ^ 2 * (R : ℝ) ^ 2000 :=
                      mul_le_mul_of_nonneg_right
                        (pow_le_pow_left₀ (by positivity) hR_pow90_r 2) (by positivity)
                  _ = (R : ℝ) ^ 2002 := by ring
                  _ < 49 * (R : ℝ) ^ 24499 := by
                      calc (R : ℝ) ^ 2002 < (R : ℝ) ^ 24499 :=
                            pow_lt_pow_right₀ (by linarith) (by decide)
                        _ ≤ 49 * (R : ℝ) ^ 24499 :=
                            le_mul_of_one_le_left (by positivity) (by norm_num)
            _ ≤ (((50 - 1 : ℕ) : ℝ) / 4) * (1 / (81 * (R : ℝ) ^ 1000)) ^ 2 * t₀ ^ 48 := by
                push_cast
                exact mul_le_mul_of_nonneg_left ht₀48 (by positivity)
        · -- `h_upper`: `(4 * R^490)^3 * (400 * (t₀ + δ₂)^48 * δ₂^3 + 2 * η * δ₂) < 1`
          have ht₀_le1 : t₀ ≤ 1 := (ht_bounds (g 0) (hgS 0)).2
          have hδ₂_eq : δ₂ = 1 / ((2 : ℝ) ^ 25 * (R : ℝ) ^ 490) := by
            dsimp [δ₂]; rw [hN₂_cast]
          have hδ₂_le1 : δ₂ ≤ 1 := by
            rw [hδ₂_eq]
            exact div_le_one_of_le₀
              (by have h1 : (1 : ℝ) ≤ (R : ℝ) ^ 490 := one_le_pow₀ (by linarith)
                  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 25 := by norm_num
                  exact one_le_mul_of_one_le_of_one_le h2 h1)
              (by positivity)
          have hsum48 : (t₀ + δ₂) ^ 48 ≤ (2 : ℝ) ^ 48 :=
            pow_le_pow_left₀ (by linarith [ht₀_half, show (0 : ℝ) < δ₂ by dsimp [δ₂]; positivity])
              (by linarith) 48
          have hterm1 : (4 * (R : ℝ) ^ 490) ^ 3 *
              (8 * (50 : ℝ) * (t₀ + δ₂) ^ 48 * δ₂ ^ 3) < 1 / 2 := by
            calc (4 * (R : ℝ) ^ 490) ^ 3 * (8 * (50 : ℝ) * (t₀ + δ₂) ^ 48 * δ₂ ^ 3)
                ≤ (4 * (R : ℝ) ^ 490) ^ 3 * (8 * (50 : ℝ) * (2 : ℝ) ^ 48 * δ₂ ^ 3) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hsum48 (by norm_num)) (by dsimp [δ₂]; positivity)
              _ = (64 * 400 * (2 : ℝ) ^ 48) / ((2 : ℝ) ^ 25) ^ 3 := by
                  rw [hδ₂_eq]
                  field_simp [ne_of_gt hR_pos]; ring
              _ < 1 / 2 := by norm_num
          have hterm2 : (4 * (R : ℝ) ^ 490) ^ 3 * (2 * η * δ₂) < 1 / 2 := by
            dsimp [η]; rw [hδ₂_eq]
            have hsimp : (4 * (R : ℝ) ^ 490) ^ 3 *
                (2 * ((2 : ℝ) ^ 49 * (R : ℝ) / (R : ℝ) ^ 24500) *
                  (1 / ((2 : ℝ) ^ 25 * (R : ℝ) ^ 490))) =
                (64 * (2 : ℝ) ^ 25) / (R : ℝ) ^ 23519 := by
              field_simp [ne_of_gt hR_pos]; ring
            rw [hsimp, div_lt_div_iff₀ (by positivity) (by norm_num)]
            calc (64 * (2 : ℝ) ^ 25) * 2 < (2 : ℝ) ^ 90 := by norm_num
              _ ≤ (R : ℝ) ^ 1 := by rw [pow_one]; exact hR_pow90_r
              _ ≤ 1 * (R : ℝ) ^ 23519 := by
                  rw [one_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)
          rw [show (50 - 2 : ℕ) = 48 by decide, Nat.cast_ofNat, mul_add]
          linarith

  -- === Bound 3: `S₃.card ≤ 5 * (R ^ 409 + 1)` via `D₆` (`no_six_points_in_d6_box`) with `N₆ = R ^ 409` ===
  have hS₃_card : S₃.card ≤ 5 * (R ^ 409 + 1) := by
    let N₆ : ℕ := R ^ 409
    have hN₆_pos : (0 : ℝ) < (N₆ : ℝ) := by dsimp [N₆]; positivity
    let bin₆ : ℕ → ℕ := fun m => Nat.floor (t m * (N₆ : ℝ))
    rw [← Finset.card_range (R ^ 409 + 1)]
    refine card_le_mul_of_fiber_bound S₃ (Finset.range (R ^ 409 + 1)) bin₆ 5 ?_ ?_
    · intro m hm
      have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.floor_le_of_le
      calc t m * (N₆ : ℝ) ≤ 1 * (N₆ : ℝ) :=
            mul_le_mul_of_nonneg_right (ht_bounds m hmS).2 (le_of_lt hN₆_pos)
        _ = ((R ^ 409 : ℕ) : ℝ) := by dsimp [N₆]; ring
    · intro b _
      by_contra! hgt
      let F := S₃.filter (fun m => bin₆ m = b)
      have hinjF : ∀ a ∈ F, ∀ b' ∈ F, t a = t b' → a = b' :=
        fun a ha b' hb' => ht_inj a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
          b' (Finset.mem_filter.mp (Finset.mem_filter.mp hb').1).1
      obtain ⟨g, hg_mem, hg_mono⟩ :=
        exists_strictMono_fin_of_injOn 6 F t hinjF (Nat.succ_le_of_lt hgt)
      have hgS₃ : ∀ i, g i ∈ S₃ := fun i => (Finset.mem_filter.mp (hg_mem i)).1
      have hgS : ∀ i, g i ∈ S := fun i => (Finset.mem_filter.mp (hgS₃ i)).1
      have hg_bin : ∀ i, bin₆ (g i) = b := fun i => (Finset.mem_filter.mp (hg_mem i)).2
      let δ₆ : ℝ := 1 / (N₆ : ℝ)
      let t₀ : ℝ := t (g 0)
      have ht₀_bulk1 : 1 / (R : ℝ) < t₀ := (Finset.mem_filter.mp (hgS₃ 0)).2.1
      have ht₀_bulk2 : 1 / (R : ℝ) < |1 - 2 * t₀ ^ 50| := (Finset.mem_filter.mp (hgS₃ 0)).2.2
      have ht₀_pos : 0 < t₀ := lt_trans (one_div_pos.mpr hR_pos) ht₀_bulk1
      have ht5_span : t (g 5) ≤ t₀ + δ₆ := by
        have h1 : (b : ℝ) ≤ t (g 0) * (N₆ : ℝ) := by
          rw [← hg_bin 0]
          exact Nat.floor_le (mul_nonneg (le_of_lt ht₀_pos) (le_of_lt hN₆_pos))
        have h2 : t (g 5) * (N₆ : ℝ) < (b : ℝ) + 1 := by
          rw [← hg_bin 5]; exact Nat.lt_floor_add_one _
        have h3 : (t (g 5) - t₀) * (N₆ : ℝ) < 1 := by dsimp [t₀]; linarith
        have h4 : t (g 5) - t₀ < 1 / (N₆ : ℝ) := (lt_div_iff₀ hN₆_pos).mpr h3
        dsimp [δ₆]; linarith
      -- Threshold bounds from `rThresholdD6 ≤ R`
      have hC_up : d6UpperConst 50 ≤ (R : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans ceil_d6Upper_le_rThresholdD6 hR_d6)
      have hC_lip : d6LipConst 50 ≤ (R : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans ceil_d6Lip_le_rThresholdD6 hR_d6)
      have hw_pos : 0 < d6WronskConst 50 := d6WronskConst_pos (d := 50) (by decide)
      have hC_w : 1 / (R : ℝ) ≤ d6WronskConst 50 := by
        have h2 : (d6WronskConst 50)⁻¹ ≤ (R : ℝ) :=
          le_trans (Nat.le_ceil _)
            (by exact_mod_cast le_trans ceil_d6WronskInv_le_rThresholdD6 hR_d6)
        rw [one_div]
        exact (inv_le_comm₀ hR_pos hw_pos).mpr h2
      have hη_half : η ≤ 1 / 2 := by
        have : 2 * η < 1 := lt_trans hη_small (by
          dsimp [gap]
          rw [div_lt_one (by positivity)]
          have : (1 : ℝ) < 81 * (R : ℝ) ^ 1000 := by
            have : (1 : ℝ) ≤ (R : ℝ) ^ 1000 := one_le_pow₀ (by linarith)
            linarith
          exact this)
        linarith
      have hW_tail_lo : 1 / (2 * (R : ℝ) ^ 191) ≤
          (1 / 2) * d6WronskConst 50 * t₀ ^ (4 * 50 - 11) * |1 - 2 * t₀ ^ 50| := by
        have ht189 : (1 / (R : ℝ)) ^ 189 ≤ t₀ ^ 189 :=
          pow_le_pow_left₀ (le_of_lt (one_div_pos.mpr hR_pos)) (le_of_lt ht₀_bulk1) 189
        have hsub_num : 4 * 50 - 11 = 189 := by decide
        rw [hsub_num]
        calc 1 / (2 * (R : ℝ) ^ 191)
            = (1 / 2) * (1 / (R : ℝ)) * (1 / (R : ℝ)) ^ 189 * (1 / (R : ℝ)) := by
              field_simp [ne_of_gt hR_pos]
          _ ≤ (1 / 2) * d6WronskConst 50 * t₀ ^ 189 * |1 - 2 * t₀ ^ 50| := by
              have hleft_pos : 0 ≤ (1 / 2 : ℝ) * d6WronskConst 50 * t₀ ^ 189 :=
                mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hw_pos))
                  (pow_nonneg (le_of_lt ht₀_pos) 189)
              refine mul_le_mul (mul_le_mul
                (mul_le_mul_of_nonneg_left hC_w (by norm_num))
                ht189 (pow_nonneg (le_of_lt (one_div_pos.mpr hR_pos)) 189)
                (mul_nonneg (by norm_num) (le_of_lt hw_pos)))
                (le_of_lt ht₀_bulk2) (le_of_lt (one_div_pos.mpr hR_pos)) hleft_pos
      refine no_six_points_in_d6_box (d := 50) (by decide)
        (fun i => x (g i)) (fun i => u (g i)) (fun i => v (g i))
        (X_hi := X_hi) (t₀ := t₀) (δ := δ₆) (gap := gap) (η := η)
        (fun i => hx_pos (g i) (hgS i))
        (fun i => hx_r_hi (g i) (hgS i))
        ht₀_pos
        (by dsimp [δ₆]; positivity) hgap_pos (le_of_lt hη_pos) hη_half
        (le_refl _)
        (fun i => ht_gap (g i.castSucc) (hgS i.castSucc) (g i.succ) (hgS i.succ)
          (hg_mono i.castSucc i.succ i.castSucc_lt_succ))
        ht5_span (ht_34 (g 5) (hgS 5))
        (fun i => herr_m (g i) (hgS i)) ?_ ?_ ?_
      · -- `h_lip`: `d6LipConst 50 * δ₆ ≤ (1/2) * d6WronskConst 50 * t₀^189 * |1 - 2 t₀^50|`
        refine le_trans ?_ hW_tail_lo
        dsimp [δ₆, N₆]; push_cast
        calc d6LipConst 50 * (1 / (R : ℝ) ^ 409)
            ≤ (R : ℝ) * (1 / (R : ℝ) ^ 409) :=
              mul_le_mul_of_nonneg_right hC_lip (by positivity)
          _ = 1 / (R : ℝ) ^ 408 := by field_simp [ne_of_gt hR_pos]
          _ ≤ 1 / (2 * (R : ℝ) ^ 191) := by
              refine one_div_le_one_div_of_le (by positivity) ?_
              calc 2 * (R : ℝ) ^ 191 ≤ (R : ℝ) * (R : ℝ) ^ 191 :=
                    mul_le_mul_of_nonneg_right hR_ge2 (by positivity)
                _ = (R : ℝ) ^ 192 := by ring
                _ ≤ (R : ℝ) ^ 408 := pow_le_pow_right₀ (by linarith) (by decide)
      · -- `h_pert`: `17694720 * η < (1/2) * d6WronskConst 50 * t₀^189 * |1 - 2 t₀^50| * gap^15`
        refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hW_tail_lo (by positivity))
        dsimp [η, gap]
        have hsimp_lhs : (17694720 : ℝ) * ((2 : ℝ) ^ 49 * (R : ℝ) / (R : ℝ) ^ 24500) =
            (17694720 * (2 : ℝ) ^ 49) / (R : ℝ) ^ 24499 := by
          field_simp [ne_of_gt hR_pos]
        have hsimp_rhs : 1 / (2 * (R : ℝ) ^ 191) * (1 / (81 * (R : ℝ) ^ 1000)) ^ 15 =
            1 / ((2 * (81 : ℝ) ^ 15) * (R : ℝ) ^ 15191) := by
          field_simp [ne_of_gt hR_pos]
        rw [hsimp_lhs, hsimp_rhs, div_lt_div_iff₀ (by positivity) (by positivity)]
        calc (17694720 * (2 : ℝ) ^ 49) * ((2 * (81 : ℝ) ^ 15) * (R : ℝ) ^ 15191)
            = ((17694720 * (2 : ℝ) ^ 49) * (2 * (81 : ℝ) ^ 15)) * (R : ℝ) ^ 15191 := by ring
          _ < ((2 : ℝ) ^ 90) ^ 3 * (R : ℝ) ^ 15191 :=
              mul_lt_mul_of_pos_right (by norm_num) (pow_pos hR_pos 15191)
          _ ≤ (R : ℝ) ^ 3 * (R : ℝ) ^ 15191 :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) hR_pow90_r 3) (by positivity)
          _ = (R : ℝ) ^ 15194 := by ring
          _ < 1 * (R : ℝ) ^ 24499 := by
              rw [one_mul]; exact pow_lt_pow_right₀ (by linarith) (by decide)
      · -- `h_upper`: `X_hi^12 * (d6UpperConst 50 * δ₆^15 + 17694720 * η) < 1`
        have hterm1 : X_hi ^ 12 * (d6UpperConst 50 * δ₆ ^ 15) < 1 / 2 := by
          calc X_hi ^ 12 * (d6UpperConst 50 * δ₆ ^ 15)
              ≤ X_hi ^ 12 * ((R : ℝ) * δ₆ ^ 15) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hC_up (by positivity)) (by positivity)
            _ = (9 : ℝ) ^ 12 / (R : ℝ) ^ 134 := by
                dsimp [X_hi, δ₆, N₆]; push_cast
                field_simp [ne_of_gt hR_pos]
            _ < 1 / 2 := by
                rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
                calc (9 : ℝ) ^ 12 * 2 < (2 : ℝ) ^ 90 := by norm_num
                  _ ≤ (R : ℝ) ^ 1 := by rw [pow_one]; exact hR_pow90_r
                  _ ≤ 1 * (R : ℝ) ^ 134 := by
                      rw [one_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)
        have hterm2 : X_hi ^ 12 * ((17694720 : ℝ) * η) < 1 / 2 := by
          dsimp [X_hi, η]
          have hsimp : (9 * (R : ℝ) ^ 500) ^ 12 *
              ((17694720 : ℝ) * ((2 : ℝ) ^ 49 * (R : ℝ) / (R : ℝ) ^ 24500)) =
              ((9 : ℝ) ^ 12 * 17694720 * (2 : ℝ) ^ 49) / (R : ℝ) ^ 18499 := by
            field_simp [ne_of_gt hR_pos]
          rw [hsimp, div_lt_div_iff₀ (by positivity) (by norm_num)]
          calc ((9 : ℝ) ^ 12 * 17694720 * (2 : ℝ) ^ 49) * 2
              < ((2 : ℝ) ^ 90) ^ 2 := by norm_num
            _ ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hR_pow90_r 2
            _ ≤ 1 * (R : ℝ) ^ 18499 := by
                rw [one_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)
        rw [mul_add]
        linarith

  -- Combine `S₁.card + S₂.card + S₃.card ≤ branchBadConst * R^489`
  have hR_pos_nat : 0 < R := lt_of_lt_of_le (by norm_num) hR_pow90
  have hR1 : 1 ≤ R ^ 489 := nat_one_le_pow_any R 489 hR_pos_nat
  have hpow487 : R ^ 487 ≤ R ^ 489 := nat_pow_le_pow_right_any R 487 hR_pos_nat 489 (by decide)
  have hpow409 : R ^ 409 ≤ R ^ 489 := nat_pow_le_pow_right_any R 409 hR_pos_nat 489 (by decide)
  unfold branchBadConst
  calc S.card ≤ S₁.card + S₂.card + S₃.card := hS_cover
    _ ≤ 2 * (R ^ 487 + 1) + 2 * (2 ^ 74 * R ^ 489 + 1) + 5 * (R ^ 409 + 1) :=
        Nat.add_le_add (Nat.add_le_add hS₁_card hS₂_card) hS₃_card
    _ ≤ 2 * (R ^ 489 + R ^ 489) + 2 * (2 ^ 74 * R ^ 489 + R ^ 489) +
          5 * (R ^ 489 + R ^ 489) := by
        have hA : 2 * (R ^ 487 + 1) ≤ 2 * (R ^ 489 + R ^ 489) :=
          Nat.mul_le_mul_left 2 (Nat.add_le_add hpow487 hR1)
        have hB : 2 * (2 ^ 74 * R ^ 489 + 1) ≤ 2 * (2 ^ 74 * R ^ 489 + R ^ 489) :=
          Nat.mul_le_mul_left 2 (Nat.add_le_add_left hR1 _)
        have hC : 5 * (R ^ 409 + 1) ≤ 5 * (R ^ 489 + R ^ 489) :=
          Nat.mul_le_mul_left 5 (Nat.add_le_add hpow409 hR1)
        exact Nat.add_le_add (Nat.add_le_add hA hB) hC
    _ = (2 * 2 ^ 74 + 16) * R ^ 489 := by ring
    _ ≤ (2 * 2 ^ 75 + 30) * R ^ 489 := Nat.mul_le_mul_right (R ^ 489) (by norm_num)

/-- Per-`c` bad set cardinality bound across both symmetric branches: for `c ∉ pow50Set` and
`R ≥ max rThresholdD6 (c.natAbs + 4)`, at most `(2 * branchBadConst) * R ^ 489` values of
`m ∈ Icc (R^490) (2 * R^490)` satisfy `(m : ℤ)^50 - c ∈ pow50Set - pow50Set`. -/
private lemma badSet_card_le_for_single_c {c : ℤ} (hc : c ∉ pow50Set) {R : ℕ}
    (hR_d6 : rThresholdD6 ≤ R) (hR_c : c.natAbs + 4 ≤ R) :
    ((Finset.Icc (R ^ 490) (2 * R ^ 490)).filter (fun m : ℕ =>
      ∃ b₁ ∈ pow50Set, ∃ b₂ ∈ pow50Set, ((m : ℤ) ^ 50) - c = b₁ - b₂)).card ≤
      (2 * branchBadConst) * R ^ 489 := by
  classical
  have hc0 : c ≠ 0 := fun h0 => hc (h0 ▸ zero_mem_pow50Set)
  have hR_pow90 : 2 ^ 90 ≤ R := le_trans rThresholdD6_ge_pow90 hR_d6
  have hR4 : 4 ≤ R := le_trans (by norm_num) hR_pow90
  have hc_bound : |c| < (R : ℤ) ^ 490 := by
    have h1 : |c| = (c.natAbs : ℤ) := Int.abs_eq_natAbs c
    have h2 : (c.natAbs : ℤ) < (R : ℤ) := by exact_mod_cast (show c.natAbs < R by omega)
    have h3 : (R : ℤ) ≤ (R : ℤ) ^ 490 := by
      calc (R : ℤ) = (R : ℤ) ^ 1 := (pow_one _).symm
        _ ≤ (R : ℤ) ^ 490 := pow_le_pow_right₀ (by omega) (by omega)
    linarith
  let Bad : Finset ℕ := (Finset.Icc (R ^ 490) (2 * R ^ 490)).filter (fun m : ℕ =>
    ∃ b₁ ∈ pow50Set, ∃ b₂ ∈ pow50Set, ((m : ℤ) ^ 50) - c = b₁ - b₂)
  have hex_xy : ∀ m : ℕ, m ∈ Bad →
      ∃ p : ℕ × ℕ, (p.1 : ℤ) ^ 50 - (p.2 : ℤ) ^ 50 = (m : ℤ) ^ 50 - c := by
    intro m hm
    obtain ⟨_, b₁, hb₁, b₂, hb₂, heq⟩ := Finset.mem_filter.mp hm
    obtain ⟨xn, rfl⟩ := (mem_pow50Set_iff b₁).mp hb₁
    obtain ⟨yn, rfl⟩ := (mem_pow50Set_iff b₂).mp hb₂
    exact ⟨(xn, yn), heq.symm⟩
  let xy : ℕ → ℕ × ℕ := fun m =>
    if hm : m ∈ Bad then Classical.choose (hex_xy m hm) else (0, 0)
  let x : ℕ → ℤ := fun m => ((xy m).1 : ℤ)
  let y : ℕ → ℤ := fun m => ((xy m).2 : ℤ)
  have hxy_spec : ∀ m ∈ Bad, (x m) ^ 50 - (y m) ^ 50 = (m : ℤ) ^ 50 - c := by
    intro m hm
    simp only [x, y, xy, hm, ↓reduceDIte]
    exact Classical.choose_spec (hex_xy m hm)
  have hloc : ∀ m ∈ Bad,
      (m : ℤ) < x m ∧ (R : ℤ) ^ 480 ≤ y m ∧ y m < x m ∧ x m ≤ 9 * (R : ℤ) ^ 500 := by
    intro m hm
    have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    exact localize_pow50_solution hc hR4 hc_bound hm_icc.1 hm_icc.2 (hxy_spec m hm)
  -- Split `Bad` into Branch 1 (`((m : ℝ) / x m)^50 ≤ 3 / 4`) and Branch 2 (`((y m : ℝ) / x m)^50 ≤ 3 / 4`)
  let B₁ : Finset ℕ := Bad.filter (fun m => (((m : ℤ) : ℝ) / (x m : ℝ)) ^ 50 ≤ 3 / 4)
  let B₂ : Finset ℕ := Bad.filter (fun m => ((y m : ℝ) / (x m : ℝ)) ^ 50 ≤ 3 / 4)
  have hBad_sub : Bad ⊆ B₁ ∪ B₂ := by
    intro m hm
    rw [Finset.mem_union]
    by_contra hneither
    push Not at hneither
    have h1 : (3 / 4 : ℝ) < (((m : ℤ) : ℝ) / (x m : ℝ)) ^ 50 := by
      by_contra! hle
      exact hneither.1 (Finset.mem_filter.mpr ⟨hm, hle⟩)
    have h2 : (3 / 4 : ℝ) < ((y m : ℝ) / (x m : ℝ)) ^ 50 := by
      by_contra! hle
      exact hneither.2 (Finset.mem_filter.mpr ⟨hm, hle⟩)
    have hxp : (0 : ℝ) < (x m : ℝ) := by
      have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      have : (1 : ℤ) ≤ x m := by
        have := (hloc m hm).1
        have : (1 : ℤ) ≤ (R : ℤ) ^ 490 := one_le_pow₀ (by omega)
        have : (R : ℤ) ^ 490 ≤ (m : ℤ) := by exact_mod_cast hm_icc.1
        omega
      exact lt_of_lt_of_le zero_lt_one (by exact_mod_cast this)
    have hsum50 : (((m : ℤ) : ℝ) / (x m : ℝ)) ^ 50 + ((y m : ℝ) / (x m : ℝ)) ^ 50 =
        1 + (c : ℝ) / (x m : ℝ) ^ 50 := by
      rw [div_pow, div_pow]
      have hx50_ne : (x m : ℝ) ^ 50 ≠ 0 := pow_ne_zero 50 (ne_of_gt hxp)
      field_simp [hx50_ne]
      have heq_r : (x m : ℝ) ^ 50 - (y m : ℝ) ^ 50 = ((m : ℤ) : ℝ) ^ 50 - (c : ℝ) := by
        exact_mod_cast hxy_spec m hm
      linarith
    have hcx_hi : (c : ℝ) / (x m : ℝ) ^ 50 ≤ 1 / 4 := by
      have hc_r : (c : ℝ) ≤ (R : ℝ) ^ 490 := le_of_lt (by
        have := (abs_lt.mp hc_bound).2; exact_mod_cast this)
      have hx_lo_r : (R : ℝ) ^ 490 ≤ (x m : ℝ) := by
        have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        have : (R : ℤ) ^ 490 ≤ x m := le_of_lt (lt_of_le_of_lt (by exact_mod_cast hm_icc.1) (hloc m hm).1)
        exact_mod_cast this
      have hx50_lo : 4 * (R : ℝ) ^ 490 ≤ (x m : ℝ) ^ 50 := by
        calc 4 * (R : ℝ) ^ 490
            ≤ ((R : ℝ) ^ 490) ^ 49 * (R : ℝ) ^ 490 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hR4_r : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR4
              calc (4 : ℝ) = 4 ^ 1 := by norm_num
                _ ≤ (R : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) hR4_r 1
                _ ≤ ((R : ℝ) ^ 490) ^ 49 := by
                    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)
          _ = ((R : ℝ) ^ 490) ^ 50 := by ring
          _ ≤ (x m : ℝ) ^ 50 := pow_le_pow_left₀ (by positivity) hx_lo_r 50
      rw [div_le_div_iff₀ (pow_pos hxp 50) (by norm_num)]
      linarith
    linarith
  -- Apply `single_branch_card_le` to `B₁` (`u m = m`, `v m = y m`)
  have hB₁_card : B₁.card ≤ branchBadConst * R ^ 489 := by
    refine single_branch_card_le hc0 hR_d6 hR_c B₁ x (fun m => (m : ℤ)) y
      (fun m hm => Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1)
      (fun m hm => by
        have hmB := (Finset.mem_filter.mp hm).1
        have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hmB).1
        exact ⟨lt_of_le_of_lt (by exact_mod_cast hm_icc.1) (hloc m hmB).1, (hloc m hmB).2.2.2⟩)
      (fun m hm => by
        have hmB := (Finset.mem_filter.mp hm).1
        have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hmB).1
        have h480 : (R : ℤ) ^ 480 ≤ (R : ℤ) ^ 490 := pow_le_pow_right₀ (by omega) (by omega)
        exact ⟨le_trans h480 (by exact_mod_cast hm_icc.1), (hloc m hmB).1⟩)
      (fun m hm => by
        have hmB := (Finset.mem_filter.mp hm).1
        exact ⟨(hloc m hmB).2.1, (hloc m hmB).2.2.1⟩)
      (fun m hm => by
        have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
        exact Or.inl (by exact_mod_cast hm_icc.2))
      (fun m hm => by linarith [hxy_spec m (Finset.mem_filter.mp hm).1])
      (fun m hm => (Finset.mem_filter.mp hm).2)
      (fun m₁ hm₁ m₂ hm₂ hrm hry => by
        have hmB₁ := (Finset.mem_filter.mp hm₁).1
        have hmB₂ := (Finset.mem_filter.mp hm₂).1
        have hx₁_ge1 : 1 ≤ x m₁ := by
          have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hmB₁).1
          have : (1 : ℤ) ≤ (R : ℤ) ^ 490 := one_le_pow₀ (by omega)
          have : (R : ℤ) ^ 490 ≤ (m₁ : ℤ) := by exact_mod_cast hm_icc.1
          linarith [(hloc m₁ hmB₁).1]
        have hx₂_ge1 : 1 ≤ x m₂ := by
          have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hmB₂).1
          have : (1 : ℤ) ≤ (R : ℤ) ^ 490 := one_le_pow₀ (by omega)
          have : (R : ℤ) ^ 490 ≤ (m₂ : ℤ) := by exact_mod_cast hm_icc.1
          linarith [(hloc m₂ hmB₂).1]
        have hmz := eq_of_same_ratios hc0 hx₁_ge1 hx₂_ge1
          (hxy_spec m₁ hmB₁) (hxy_spec m₂ hmB₂) hrm hry
        exact_mod_cast hmz)
  -- Apply `single_branch_card_le` to `B₂` (`u m = y m`, `v m = m`)
  have hB₂_card : B₂.card ≤ branchBadConst * R ^ 489 := by
    refine single_branch_card_le hc0 hR_d6 hR_c B₂ x y (fun m => (m : ℤ))
      (fun m hm => Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1)
      (fun m hm => by
        have hmB := (Finset.mem_filter.mp hm).1
        have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hmB).1
        exact ⟨lt_of_le_of_lt (by exact_mod_cast hm_icc.1) (hloc m hmB).1, (hloc m hmB).2.2.2⟩)
      (fun m hm => by
        have hmB := (Finset.mem_filter.mp hm).1
        exact ⟨(hloc m hmB).2.1, (hloc m hmB).2.2.1⟩)
      (fun m hm => by
        have hmB := (Finset.mem_filter.mp hm).1
        have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hmB).1
        have h480 : (R : ℤ) ^ 480 ≤ (R : ℤ) ^ 490 := pow_le_pow_right₀ (by omega) (by omega)
        exact ⟨le_trans h480 (by exact_mod_cast hm_icc.1), (hloc m hmB).1⟩)
      (fun m hm => by
        have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
        exact Or.inr (by exact_mod_cast hm_icc.2))
      (fun m hm => by linarith [hxy_spec m (Finset.mem_filter.mp hm).1])
      (fun m hm => (Finset.mem_filter.mp hm).2)
      (fun m₁ hm₁ m₂ hm₂ hry hrm => by
        have hmB₁ := (Finset.mem_filter.mp hm₁).1
        have hmB₂ := (Finset.mem_filter.mp hm₂).1
        have hx₁_ge1 : 1 ≤ x m₁ := by
          have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hmB₁).1
          have : (1 : ℤ) ≤ (R : ℤ) ^ 490 := one_le_pow₀ (by omega)
          have : (R : ℤ) ^ 490 ≤ (m₁ : ℤ) := by exact_mod_cast hm_icc.1
          linarith [(hloc m₁ hmB₁).1]
        have hx₂_ge1 : 1 ≤ x m₂ := by
          have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hmB₂).1
          have : (1 : ℤ) ≤ (R : ℤ) ^ 490 := one_le_pow₀ (by omega)
          have : (R : ℤ) ^ 490 ≤ (m₂ : ℤ) := by exact_mod_cast hm_icc.1
          linarith [(hloc m₂ hmB₂).1]
        have hmz := eq_of_same_ratios hc0 hx₁_ge1 hx₂_ge1
          (hxy_spec m₁ hmB₁) (hxy_spec m₂ hmB₂) hrm hry
        exact_mod_cast hmz)
  calc Bad.card ≤ (B₁ ∪ B₂).card := Finset.card_le_card hBad_sub
    _ ≤ B₁.card + B₂.card := Finset.card_union_le _ _
    _ ≤ branchBadConst * R ^ 489 + branchBadConst * R ^ 489 := Nat.add_le_add hB₁_card hB₂_card
    _ = (2 * branchBadConst) * R ^ 489 := by ring

/-- **Greedy Difference Avoidance for `pow50Set = Set.range ((X : ℤ[X]) ^ 50).eval`:**
Every finite subset `C ⊆ ℤ \ pow50Set` admits `b ∈ pow50Set` such that `(b - C) ∩ (pow50Set - pow50Set) = ∅`. -/
public theorem hasGreedyAvoidance_pow50Set : HasGreedyAvoidance pow50Set := by
  classical
  intro C hC_disj
  let maxAbsC : ℕ := ∑ c ∈ C, c.natAbs
  let R : ℕ := max rThresholdD6 (max (maxAbsC + 4) (C.card * (2 * branchBadConst) + 1))
  have hR_d6 : rThresholdD6 ≤ R := le_max_left _ _
  have hR_abs : maxAbsC + 4 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR_card : C.card * (2 * branchBadConst) + 1 ≤ R :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  let Cand : Finset ℕ := Finset.Icc (R ^ 490) (2 * R ^ 490)
  let BadOf : ℤ → Finset ℕ := fun c =>
    Cand.filter (fun m : ℕ =>
      ∃ b₁ ∈ pow50Set, ∃ b₂ ∈ pow50Set, ((m : ℤ) ^ 50) - c = b₁ - b₂)
  let AllBad : Finset ℕ := C.biUnion BadOf
  have hAllBad_card : AllBad.card < Cand.card := by
    have hbi : AllBad.card ≤ ∑ c ∈ C, (BadOf c).card := Finset.card_biUnion_le
    have hsum_le : (∑ c ∈ C, (BadOf c).card) ≤ C.card * ((2 * branchBadConst) * R ^ 489) := by
      calc (∑ c ∈ C, (BadOf c).card)
          ≤ ∑ _c ∈ C, (2 * branchBadConst) * R ^ 489 := by
            refine Finset.sum_le_sum ?_
            intro c hcC
            have hc_abs : c.natAbs ≤ maxAbsC :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hcC
            exact badSet_card_le_for_single_c (hC_disj c hcC) hR_d6
              (le_trans (Nat.add_le_add_right hc_abs 4) hR_abs)
        _ = C.card * ((2 * branchBadConst) * R ^ 489) := by simp
    have hCand_card : Cand.card = R ^ 490 + 1 := by
      have htwo : ∀ P : ℕ, 2 * P + 1 - P = P + 1 := fun P => by omega
      dsimp [Cand]
      rw [Nat.card_Icc]
      exact htwo (R ^ 490)
    have hR_pos_nat : 0 < R :=
      lt_of_lt_of_le (by norm_num : 0 < 4) (le_trans (Nat.le_add_left 4 maxAbsC) hR_abs)
    have hR489_pos : 0 < R ^ 489 := nat_one_le_pow_any R 489 hR_pos_nat
    have hlt_R : C.card * (2 * branchBadConst) < R := Nat.lt_of_succ_le hR_card
    rw [hCand_card]
    calc AllBad.card
        ≤ (C.card * (2 * branchBadConst)) * R ^ 489 := by
          have := le_trans hbi hsum_le
          rwa [← Nat.mul_assoc] at this
      _ < R * R ^ 489 := Nat.mul_lt_mul_of_pos_right hlt_R hR489_pos
      _ = R ^ 490 := by rw [← pow_succ']
      _ < R ^ 490 + 1 := Nat.lt_succ_self _
  have hnot_sub : ¬ Cand ⊆ AllBad := fun hsub =>
    not_le_of_gt hAllBad_card (Finset.card_le_card hsub)
  rw [Finset.subset_iff] at hnot_sub
  push Not at hnot_sub
  obtain ⟨m, hmCand, hm_good⟩ := hnot_sub
  refine ⟨(m : ℤ) ^ 50, (mem_pow50Set_iff _).mpr ⟨m, rfl⟩, ?_⟩
  intro c hcC b₁ hb₁ b₂ hb₂ heq
  apply hm_good
  rw [Finset.mem_biUnion]
  exact ⟨c, hcC, Finset.mem_filter.mpr ⟨hmCand, b₁, hb₁, b₂, hb₂, heq⟩⟩

/-- **Existence of an Additive Tiling Complement for `(X : ℤ[X]) ^ 50`:** -/
public theorem pow50_tiling_complement :
    let f : ℤ[X] := (X : ℤ[X]) ^ 50
    ∃ A : Set ℤ, ∀ z, ∃! ab ∈ A ×ˢ (Set.range f.eval), z = ab.1 + ab.2 :=
  exists_unique_complement_of_hasGreedyAvoidance hasGreedyAvoidance_pow50Set

/-- **Main Affirmative Resolution of Erdős Problem #477 (`JSP-000388`):** -/
public theorem erdos_477_main :
    ∃ f : ℤ[X], 2 ≤ f.degree ∧ ∃ A : Set ℤ,
      ∀ z, ∃! ab ∈ A ×ˢ (Set.range f.eval), z = ab.1 + ab.2 := by
  refine ⟨(X : ℤ[X]) ^ 50, ?_, pow50_tiling_complement⟩
  rw [Polynomial.degree_pow, Polynomial.degree_X]
  decide

/-- **Monomial Variant (`erdos_477.variants.monomial`):** -/
public theorem erdos_477_monomial_main :
    ¬ ∀ (k : ℕ), 2 ≤ k →
      letI f := (X : ℤ[X]) ^ k
      ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 := by
  intro hall
  obtain ⟨A, hA⟩ := pow50_tiling_complement
  obtain ⟨z, hz⟩ := hall 50 (by omega) A
  exact hz (hA z)

end Erdos477Proofs

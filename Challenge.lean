/-
Copyright 2026 The Formal Conjectures Authors, Tyler Wildberger, and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Erdős Problem 477 (`JSP-000388`): Polynomial Value-Set Tiling Complements of `ℤ`

*References:*
- [erdosproblems.com/477](https://www.erdosproblems.com/477)
- [ErGr80] Erdős, P. and Graham, R. L., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathématique 28 (1980), p. 95.
- [Se59] Sekanina, M., *Notes on the factorisation of infinite cyclic groups*. Czechoslovak Math. J.
  9 (84) (1959), 485–495.
- [Bl26] Bloom, T. F., *Erdős Problem #477* (quadratic obstruction by AlphaProof and S. Adenwalla;
  even-power existence construction), `https://www.erdosproblems.com/477` (2026).
-/

@[expose] public section

open Polynomial Set

namespace Erdos477

/--
**Erdős Problem 477 (`JSP-000388`, Affirmative Resolution):**
There exists a polynomial `f : ℤ[X]` of degree at least `2` and an additive complement `A ⊆ ℤ`
such that every integer `z ∈ ℤ` has a unique representation `z = a + b` with `a ∈ A` and
`b ∈ Set.range f.eval`.
-/
theorem erdos_477 :
    ∃ f : ℤ[X], 2 ≤ f.degree ∧ ∃ A : Set ℤ,
      ∀ z, ∃! ab ∈ A ×ˢ (Set.range f.eval), z = ab.1 + ab.2 := by
  sorry

/--
**Monomial Variant (`FormalConjectures/ErdosProblems/477.lean`):**
It is *not* true that every monomial `f(X) = X^k` of degree `k ≥ 2` fails to admit a unique
additive tiling complement `A ⊆ ℤ`.
-/
theorem erdos_477.variants.monomial :
    ¬ ∀ (k : ℕ), 2 ≤ k →
      letI f := (X : ℤ[X]) ^ k
      ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 := by
  sorry

/--
**Square Value-Set Obstruction (`FormalConjectures/ErdosProblems/477.lean`, Sekanina 1959):**
The monomial `f(X) = X^2` admits no unique additive tiling complement `A ⊆ ℤ`.
-/
theorem erdos_477.variants.S_sq :
    letI f := X ^ 2
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 := by
  sorry

/--
**Quadratic Divisibility Obstruction (`FormalConjectures/ErdosProblems/477.lean`):**
No quadratic polynomial `f(X) = a X^2 + b X + c` over `ℤ` with `a ≠ 0`, `b ≠ 0`, and `a ∣ b`
admits a unique additive tiling complement `A ⊆ ℤ`.
-/
theorem erdos_477.variants.degree_two_dvd_condition_b_ne_zero {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ∣ b) :
    let f := a • X ^ 2 + b • X + C c
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 := by
  sorry

/--
**Complete Degree-2 Obstruction (AlphaProof & Adenwalla):**
No polynomial `f : ℤ[X]` of degree `2` admits a unique additive tiling complement `A ⊆ ℤ`.
-/
theorem degree_two_no_complement (f : ℤ[X]) (hf : f.degree = 2) :
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 := by
  sorry

end Erdos477

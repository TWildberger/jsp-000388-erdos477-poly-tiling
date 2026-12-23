/-
Copyright 2026 The Formal Conjectures Authors, Tyler Wildberger, and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Set.Prod
import Erdos477Proofs

/-!
# Erdős Problem 477 (`JSP-000388`): Polynomial Value-Set Tiling Complements of `ℤ` (`Solution.lean`)

Discharges every theorem in `Challenge.lean` (`Erdos477.erdos_477`,
`Erdos477.erdos_477.variants.monomial`, `Erdos477.erdos_477.variants.S_sq`,
`Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero`, and
`Erdos477.degree_two_no_complement`) unconditionally in Lean `v4.36.0` over stock Mathlib.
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
      ∀ z, ∃! ab ∈ A ×ˢ (Set.range f.eval), z = ab.1 + ab.2 :=
  Erdos477Proofs.erdos_477_main

/--
**Monomial Variant (`FormalConjectures/ErdosProblems/477.lean`):**
It is *not* true that every monomial `f(X) = X^k` of degree `k ≥ 2` fails to admit a unique
additive tiling complement `A ⊆ ℤ`.
-/
theorem erdos_477.variants.monomial :
    ¬ ∀ (k : ℕ), 2 ≤ k →
      letI f := (X : ℤ[X]) ^ k
      ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 :=
  Erdos477Proofs.erdos_477_monomial_main

/--
**Square Value-Set Obstruction (`FormalConjectures/ErdosProblems/477.lean`, Sekanina 1959):**
The monomial `f(X) = X^2` admits no unique additive tiling complement `A ⊆ ℤ`.
-/
theorem erdos_477.variants.S_sq :
    letI f := X ^ 2
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 :=
  Erdos477Proofs.s_sq_no_complement

/--
**Quadratic Divisibility Obstruction (`FormalConjectures/ErdosProblems/477.lean`):**
No quadratic polynomial `f(X) = a X^2 + b X + c` over `ℤ` with `a ≠ 0`, `b ≠ 0`, and `a ∣ b`
admits a unique additive tiling complement `A ⊆ ℤ`.
-/
theorem erdos_477.variants.degree_two_dvd_condition_b_ne_zero {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ∣ b) :
    let f := a • X ^ 2 + b • X + C c
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 :=
  Erdos477Proofs.degree_two_dvd_b_ne_zero_no_complement ha hb hab

/--
**Complete Degree-2 Obstruction (AlphaProof & Adenwalla):**
No polynomial `f : ℤ[X]` of degree `2` admits a unique additive tiling complement `A ⊆ ℤ`.
-/
theorem degree_two_no_complement (f : ℤ[X]) (hf : f.degree = 2) :
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 :=
  Erdos477Proofs.degree_two_no_complement_main f hf

end Erdos477

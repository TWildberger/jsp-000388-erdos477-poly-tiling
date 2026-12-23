/-
Copyright 2026 The Formal Conjectures Authors, Tyler Wildberger, and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification and Axiom Audit (`Audit.lean`)

Verifies at elaboration time that:
1. All five public theorems in `Solution.lean` (`Erdos477.erdos_477`,
   `Erdos477.erdos_477.variants.monomial`, `Erdos477.erdos_477.variants.S_sq`,
   `Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero`, and
   `Erdos477.degree_two_no_complement`) depend strictly on standard Lean axioms inside
   `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool` /
   `native_decide`, and `0` custom axioms).
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Erdos477.erdos_477,
    ``Erdos477.erdos_477.variants.monomial,
    ``Erdos477.erdos_477.variants.S_sq,
    ``Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero,
    ``Erdos477.degree_two_no_complement
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
  logInfo m!"[AUDIT PASS] All 5 Erdos477 target theorems verified with standard axioms only."

#check Erdos477.erdos_477
#check Erdos477.erdos_477.variants.monomial
#check Erdos477.erdos_477.variants.S_sq
#check Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero
#check Erdos477.degree_two_no_complement

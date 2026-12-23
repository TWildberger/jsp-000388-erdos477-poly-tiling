/-
Copyright 2026 The Formal Conjectures Authors, Tyler Wildberger, and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-!
# Transfinite / Enumerated Greedy Tiling Engine (`GreedyTiling.lean`)

Implements Bloom's greedy construction: for any subset `B ⊆ ℤ` satisfying the finite avoidance
property `HasGreedyAvoidance B` (for every finite `C ⊆ ℤ \ B`, there exists `b ∈ B` such that
`(b - C) ∩ (B - B) = ∅`), there exists an additive complement `A ⊆ ℤ` such that every `z ∈ ℤ`
has a unique representation `z = a + b` with `(a, b) ∈ A ×ˢ B`.
-/

@[expose] public section

open Set

namespace Erdos477Proofs

/-- Bloom's finite difference-avoidance criterion for a set `B ⊆ ℤ`:
for every finite subset `C ⊆ ℤ` disjoint from `B`, there exists `b ∈ B` such that
`b - c ≠ b₁ - b₂` for all `c ∈ C` and `b₁, b₂ ∈ B`. -/
public def HasGreedyAvoidance (B : Set ℤ) : Prop :=
  ∀ C : Finset ℤ, (∀ c ∈ C, c ∉ B) →
    ∃ b ∈ B, ∀ c ∈ C, ∀ b₁ ∈ B, ∀ b₂ ∈ B, b - c ≠ b₁ - b₂

/-- A finite set `S : Finset ℤ` forms a direct sum `S ⊕ B` with `B : Set ℤ` if all pairwise sums
`a + b` (`a ∈ S`, `b ∈ B`) determine `a` (and hence `b`) uniquely. -/
private def IsDirectWith (S : Finset ℤ) (B : Set ℤ) : Prop :=
  ∀ a₁ ∈ S, ∀ a₂ ∈ S, ∀ b₁ ∈ B, ∀ b₂ ∈ B, a₁ + b₁ = a₂ + b₂ → a₁ = a₂

/-- Explicit surjection `ℕ → ℤ` (`0, -1, 1, -2, 2, ...`). -/
private def enumInt (n : ℕ) : ℤ :=
  if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n / 2 + 1 : ℕ) : ℤ))

private lemma enumInt_surjective : Function.Surjective enumInt := by
  intro z
  by_cases hz : 0 ≤ z
  · refine ⟨2 * z.toNat, ?_⟩
    have hmod : (2 * z.toNat) % 2 = 0 := Nat.mul_mod_right 2 z.toNat
    simp only [enumInt, hmod, ↓reduceIte]
    omega
  · refine ⟨2 * (-z - 1).toNat + 1, ?_⟩
    have hmod : (2 * (-z - 1).toNat + 1) % 2 = 1 := by omega
    simp only [enumInt, hmod, one_ne_zero, ↓reduceIte]
    omega

/-- Single greedy extension step: given `S` with `IsDirectWith S B` and a target `z : ℤ`, extends
`S` to `S' ⊇ S` preserving `IsDirectWith S' B` and representing `z ∈ S' + B`. -/
private noncomputable def greedyStep {B : Set ℤ} (hB : HasGreedyAvoidance B) (z : ℤ)
    (st : { S : Finset ℤ // IsDirectWith S B }) :
    { S' : Finset ℤ //
        IsDirectWith S' B ∧ st.1 ⊆ S' ∧ ∃ a ∈ S', ∃ b ∈ B, z = a + b } := by
  classical
  by_cases hex : ∃ a ∈ st.1, ∃ b ∈ B, z = a + b
  · exact ⟨st.1, st.2, Finset.Subset.refl _, hex⟩
  · let C : Finset ℤ := st.1.image (fun a => z - a)
    have hC_disj : ∀ c ∈ C, c ∉ B := by
      intro c hc hcB
      rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
      exact hex ⟨a, ha, z - a, hcB, by omega⟩
    have hex_b := hB C hC_disj
    let b : ℤ := Classical.choose hex_b
    have hb_spec := Classical.choose_spec hex_b
    have hbB : b ∈ B := hb_spec.1
    have hb_avoid : ∀ c ∈ C, ∀ b₁ ∈ B, ∀ b₂ ∈ B, b - c ≠ b₁ - b₂ := hb_spec.2
    let S' : Finset ℤ := insert (z - b) st.1
    have hdir' : IsDirectWith S' B := by
      intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
      rcases Finset.mem_insert.mp ha₁ with rfl | ha₁S
      · rcases Finset.mem_insert.mp ha₂ with rfl | ha₂S
        · rfl
        · exfalso
          have hmem : z - a₂ ∈ C := Finset.mem_image_of_mem _ ha₂S
          exact hb_avoid (z - a₂) hmem b₁ hb₁ b₂ hb₂ (by omega)
      · rcases Finset.mem_insert.mp ha₂ with rfl | ha₂S
        · exfalso
          have hmem : z - a₁ ∈ C := Finset.mem_image_of_mem _ ha₁S
          exact hb_avoid (z - a₁) hmem b₂ hb₂ b₁ hb₁ (by omega)
        · exact st.2 a₁ ha₁S a₂ ha₂S b₁ hb₁ b₂ hb₂ heq
    refine ⟨S', hdir', Finset.subset_insert (z - b) st.1, ?_⟩
    exact ⟨z - b, Finset.mem_insert_self (z - b) st.1, b, hbB, by omega⟩

private noncomputable def greedyChain {B : Set ℤ} (hB : HasGreedyAvoidance B) :
    ℕ → { S : Finset ℤ // IsDirectWith S B }
  | 0 => ⟨∅, by intro a₁ ha₁; exact absurd ha₁ (Finset.notMem_empty a₁)⟩
  | n + 1 =>
      let nxt := greedyStep hB (enumInt n) (greedyChain hB n)
      ⟨nxt.1, nxt.2.1⟩

private lemma greedyChain_mono {B : Set ℤ} (hB : HasGreedyAvoidance B) {m n : ℕ} (hmn : m ≤ n) :
    (greedyChain hB m).1 ⊆ (greedyChain hB n).1 := by
  induction hmn with
  | refl => exact Finset.Subset.refl _
  | @step k _ ih =>
      exact ih.trans (greedyStep hB (enumInt k) (greedyChain hB k)).2.2.1

private lemma greedyChain_covers {B : Set ℤ} (hB : HasGreedyAvoidance B) (n : ℕ) :
    ∃ a ∈ (greedyChain hB (n + 1)).1, ∃ b ∈ B, enumInt n = a + b :=
  (greedyStep hB (enumInt n) (greedyChain hB n)).2.2.2

/-- **Bloom's Greedy Tiling Theorem:**
If `B ⊆ ℤ` satisfies `HasGreedyAvoidance B`, then `B` admits an additive complement `A ⊆ ℤ`
giving every integer `z ∈ ℤ` a unique representation `z = a + b` with `(a, b) ∈ A ×ˢ B`. -/
public theorem exists_unique_complement_of_hasGreedyAvoidance {B : Set ℤ}
    (hB : HasGreedyAvoidance B) :
    ∃ A : Set ℤ, ∀ z : ℤ, ∃! ab ∈ A ×ˢ B, z = ab.1 + ab.2 := by
  let A : Set ℤ := ⋃ n : ℕ, ((greedyChain hB n).1 : Set ℤ)
  refine ⟨A, ?_⟩
  intro z
  obtain ⟨n, rfl⟩ := enumInt_surjective z
  obtain ⟨a, ha, b, hb, hsum⟩ := greedyChain_covers hB n
  have haA : a ∈ A := Set.mem_iUnion.mpr ⟨n + 1, ha⟩
  refine ⟨(a, b), ⟨⟨haA, hb⟩, hsum⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨⟨ha'A, hb'⟩, hsum'⟩
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha'A
  let N : ℕ := max (n + 1) m
  have haN : a ∈ (greedyChain hB N).1 :=
    greedyChain_mono hB (le_max_left (n + 1) m) ha
  have ha'N : a' ∈ (greedyChain hB N).1 :=
    greedyChain_mono hB (le_max_right (n + 1) m) hm
  have heq_a : a' = a :=
    (greedyChain hB N).2 a' ha'N a haN b' hb' b hb (by omega)
  have heq_b : b' = b := by omega
  exact Prod.ext heq_a heq_b

end Erdos477Proofs

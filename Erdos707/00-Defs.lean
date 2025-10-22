import Mathlib.Data.ZMod.Defs

/-- A Sidon set `A` is a set where all pairwise sums `i + j` are unique,
up to swapping the addends. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ ⦃i₁ i₂ j₁ j₂ : α⦄, i₁ ∈ A → i₂ ∈ A → j₁ ∈ A → j₂ ∈ A →
    i₁ + i₂ = j₁ + j₂ →
      (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- `B` is a perfect difference set modulo `v` if there is a bijection between
non-zero residues mod `v` and distinct differences `a - b`, where `a, b ∈ B`. -/
def IsPerfectDifferenceSetModulo (B : Set ℤ) (v : ℕ) : Prop :=
  B.offDiag.BijOn (fun (a, b) => (a - b : ZMod v)) {x : ZMod v | x ≠ 0}

/-
END DEFINITIONS
-/

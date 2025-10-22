import Erdos707.«00-Defs»

/-
We begin by proving some "consistency check" results on our definitions,
to make sure they have not gone wrong.

After these results, the definition of Sidon set isn't actually used
until the very end of the file, when giving concrete counterexamples.
-/
/-- Differences are injective on `A.offDiag`. -/
def IsSidonSubtractive' {α : Type*} [AddGroup α] (A : Set α) : Prop :=
  (A.offDiag).InjOn (fun (p : α × α) => p.1 - p.2)

/-- An (additive) Sidon set implies "subtractive Sidon":
equality of differences on `A.offDiag` forces equality of ordered pairs. -/
lemma IsSidon.isSidonSubtractive'
    {α : Type*} [AddCommGroup α] {A : Set α}
    (hA : IsSidon (A := A)) :
    IsSidonSubtractive' A := by
  -- Unfold the goal: injectivity on `A.offDiag` for the difference map.
  intro p hp q hq hdiff
  rcases p with ⟨a₁, a₂⟩
  rcases q with ⟨b₁, b₂⟩
  -- Decode membership in `offDiag`.
  have hpa : a₁ ∈ A ∧ a₂ ∈ A ∧ a₁ ≠ a₂ := by
    simpa [Set.offDiag, Set.mem_setOf] using hp
  have hqb : b₁ ∈ A ∧ b₂ ∈ A ∧ b₁ ≠ b₂ := by
    simpa [Set.offDiag, Set.mem_setOf] using hq
  -- From `a₁ - a₂ = b₁ - b₂`, derive `a₁ + b₂ = b₁ + a₂`.
  have hsum : a₁ + b₂ = b₁ + a₂ := by
    have := congrArg (fun t => t + a₂ + b₂) hdiff
    -- simplify both sides
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  -- Apply the Sidon property to the pairs `(a₁,b₂)` and `(b₁,a₂)`.
  have h := hA (i₁ := a₁) (i₂ := b₂) (j₁ := b₁) (j₂ := a₂)
                hpa.1 hqb.2.1 hqb.1 hpa.2.1 hsum
  -- Only the non-swapped case can occur; the swapped case contradicts `offDiag`.
  cases h with
  | inl hpair =>
      -- `a₁ = b₁` and `b₂ = a₂` ⇒ pairs are equal.
      apply Prod.ext
      · exact hpair.left
      · simpa using hpair.right.symm
  | inr hswap =>
      -- Swapped would force `a₁ = a₂`, contradicting `a₁ ≠ a₂`.
      exact (hpa.2.2 hswap.left).elim

/-- "Subtractive Sidon" implies (additive) Sidon.
If differences are injective on `A.offDiag`, then equal sums force equality
of addend pairs up to swapping. -/
lemma IsSidonSubtractive'.isSidon
    {α : Type*} [AddCommGroup α] {A : Set α}
    (hA : IsSidonSubtractive' (A := A)) :
    IsSidon (A := A) := by
  intro i₁ i₂ j₁ j₂ hi₁ hi₂ hj₁ hj₂ hsum
  by_cases h₁ : i₁ = j₁
  · have : i₁ + i₂ = i₁ + j₂ := by simpa [h₁] using hsum
    have hj : i₂ = j₂ := by simpa using add_left_cancel this
    exact Or.inl ⟨h₁, hj⟩
  by_cases h₂ : i₂ = j₂
  · have : i₁ + i₂ = j₁ + i₂ := by simpa [h₂] using hsum
    have hi : i₁ = j₁ := by simpa using add_right_cancel this
    exact Or.inl ⟨hi, h₂⟩
  -- now `h₁ : i₁ ≠ j₁` and `h₂ : i₂ ≠ j₂`
  have hdiff : i₁ - j₁ = j₂ - i₂ := by
    have t := congrArg (fun t => t + (-j₁) + (-i₂)) hsum
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using t
  -- offDiag memberships
  have hi_off : (i₁, j₁) ∈ A.offDiag := by
    -- ⟨i₁∈A, j₁∈A, i₁ ≠ j₁⟩
    simpa [Set.offDiag, Set.mem_setOf] using And.intro hi₁ (And.intro hj₁ h₁)
  have h₂' : j₂ ≠ i₂ := fun h => h₂ h.symm
  have hj_off : (j₂, i₂) ∈ A.offDiag := by
    -- ⟨j₂∈A, i₂∈A, j₂ ≠ i₂⟩
    simpa [Set.offDiag, Set.mem_setOf] using And.intro hj₂ (And.intro hi₂ h₂')
  -- Injectivity of differences on offDiag
  have := hA hi_off hj_off hdiff
  rcases Prod.ext_iff.mp this with ⟨hij, hji⟩
  exact Or.inr ⟨hij, hji.symm⟩

/-- A perfect difference set modulo `v` is (integer) subtractive Sidon. -/
lemma IsPerfectDifferenceSetModulo.isSidonSubtractive_int
    {B : Set ℤ} {v : ℕ} [NeZero v]
    (h : IsPerfectDifferenceSetModulo B v) :
    IsSidonSubtractive' (A := B) := by
  -- We need: injective (on `B.offDiag`) for `(a,b) ↦ (a - b : ℤ)`.
  -- From the `BijOn`, we have injectivity for `(a,b) ↦ (a - b : ZMod v)`.
  intro p hp q hq hdiff
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  have hinj : (B.offDiag).InjOn (fun (p : ℤ × ℤ) => (p.1 - p.2 : ZMod v)) :=
    h.injOn
  -- Cast the integer equality of differences into `ZMod v`.
  have hmod : ((a - b : ℤ) : ZMod v) = ((c - d : ℤ) : ZMod v) := by
    simpa using congrArg (fun z : ℤ => (z : ZMod v)) hdiff
  -- Apply injectivity on `B.offDiag` for the `ZMod v`-valued difference map.
  have : (fun p : ℤ × ℤ => (p.1 - p.2 : ZMod v)) (a, b)
        = (fun p : ℤ × ℤ => (p.1 - p.2 : ZMod v)) (c, d) := by
    simpa using hmod
  exact hinj hp hq this

/-- **Perfect difference set ⇒ additive Sidon (over `ℤ`)**. -/
lemma IsPerfectDifferenceSetModulo.isSidon_int
    {B : Set ℤ} {v : ℕ} [NeZero v]
    (h : IsPerfectDifferenceSetModulo B v) :
    IsSidon (A := B) := by
  -- Chain PDS ⇒ subtractive Sidon ⇒ additive Sidon.
  exact
    (IsSidonSubtractive'.isSidon (A := B)
      (IsPerfectDifferenceSetModulo.isSidonSubtractive_int (B := B) (v := v) h))

import Erdos707.«12-Counterexamples»

/-
MAIN THEOREMS
-/

/--
**Erd\H{o}s problem 707**:
Any finite Sidon set of natural numbers can be embedded in a perfect difference
set modulo `v` for some `v ≠ 0`.
-/
def erdos_707 : Prop :=
  ∀ A : Set ℕ, A.Finite → IsSidon A →
    ∃ (B : Set ℤ) (v : ℕ),
      v ≠ 0 ∧
      (↑) '' A ⊆ B ∧
      IsPerfectDifferenceSetModulo B v

/--
**Erdős problem 707 (prime-modulus version)**:
Any finite Sidon set (of natural numbers) embeds in a perfect difference set
modulo `p^2 + p + 1` for some prime `p`.
-/
def erdos_707_prime : Prop :=
  ∀ (A : Set ℕ), A.Finite → IsSidon A →
    ∃ (B : Set ℤ) (p : ℕ),
      Nat.Prime p ∧
      (↑) '' A ⊆ B ∧
      IsPerfectDifferenceSetModulo B (p * p + p + 1)

/--
**Erdős problem 707 (allowing negatives)**:
Any finite Sidon set (of integers, possibly negative) can be embedded in
a perfect difference set modulo `v` for some `v ≠ 0`.
-/
def erdos_707_integer : Prop :=
  ∀ A : Set ℤ, A.Finite → IsSidon A →
    ∃ (B : Set ℤ) (v : ℕ),
      v ≠ 0 ∧
      A ⊆ B ∧
      IsPerfectDifferenceSetModulo B v

/-- If there exists a finite Sidon set `A` that does *not* extend to any perfect
difference set modulo any `v`, then `erdos_707` is false. -/
lemma not_erdos_707_given_counterexample
    (A : Set ℕ)
    (hA_fin : A.Finite)
    (hA_sidon : IsSidon A)
    (noExt : ∀ (B : Set ℤ) (v : ℕ),
               ¬ (v ≠ 0 ∧ (↑) '' A ⊆ B ∧ IsPerfectDifferenceSetModulo B v)) :
  ¬ erdos_707 := by
  intro h
  obtain ⟨B, v, hs⟩ := h A hA_fin hA_sidon
  exact noExt B v hs

/--
If there exists a finite Sidon set `A` that does *not* extend
to any perfect difference set modulo `p^2 + p + 1` for any prime `p`,
then `erdos_707_prime` is false.
-/
lemma not_erdos_707_prime_given_counterexample
    (A : Set ℕ)
    (hA_fin : A.Finite)
    (hA_sidon : IsSidon A)
    (noExt :
      ∀ (B : Set ℤ) (p : ℕ),
        ¬ (Nat.Prime p ∧ (↑) '' A ⊆ B ∧ IsPerfectDifferenceSetModulo B (p * p + p + 1))) :
  ¬ erdos_707_prime := by
  intro h
  obtain ⟨B, p, hs⟩ := h A hA_fin hA_sidon
  exact noExt B p hs

/-- If there exists a finite Sidon set `A` that does *not* extend to any perfect
difference set modulo any `v`, then `erdos_707` is false. -/
lemma not_erdos_707_integer_given_counterexample
    (A : Set ℤ)
    (hA_fin : A.Finite)
    (hA_sidon : IsSidon A)
    (noExt : ∀ (B : Set ℤ) (v : ℕ),
               ¬ (v ≠ 0 ∧ A ⊆ B ∧ IsPerfectDifferenceSetModulo B v)) :
  ¬ erdos_707_integer := by
  intro h
  obtain ⟨B, v, hs⟩ := h A hA_fin hA_sidon
  exact noExt B v hs

/--
The Sidon set {1, 2, 4, 8} does not extend to a perfect difference set
modulo p * p + p + 1 for any prime p.
-/
theorem not_erdos_707P : ¬ erdos_707_prime :=
  not_erdos_707_prime_given_counterexample
    counterexampleP
    counterexampleP_finite
    counterexampleP_Sidon
    counterexampleP_noExt

/--
(Hall 1947)
The Sidon set {-8, -6, 0, 1, 4} does not extend to a perfect difference set
modulo v for any nonnegative v.
-/
theorem not_erdos_707H : ¬ erdos_707_integer :=
  not_erdos_707_integer_given_counterexample
    counterexampleH
    counterexampleH_finite
    counterexampleH_Sidon
    counterexampleH_noExt

/--
(This is the previous example, translated into the positive integers.)
The Sidon set {1, 3, 9, 10, 13} = 9 + {-8, -6, 0, 1, 4} does not extend
to a perfect difference set modulo v for any nonnegative v.
-/
theorem not_erdos_707H2 : ¬ erdos_707 :=
  not_erdos_707_given_counterexample
    counterexampleH2
    counterexampleH2_finite
    counterexampleH2_Sidon
    counterexampleH2_noExt

/--
The Sidon set {1, 2, 4, 8, 13} does not extend to a perfect difference set
modulo v for any nonnegative v.
-/
theorem not_erdos_707AM : ¬ erdos_707 :=
  not_erdos_707_given_counterexample
    counterexampleAM
    counterexampleAM_finite
    counterexampleAM_Sidon
    counterexampleAM_noExt

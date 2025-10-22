import Erdos707.«11-Contradictions»

/-
Now we do prove a few things are Sidon sets and such.
-/
def counterexampleP : Set ℕ := {1, 2, 4, 8}
def counterexamplePFin : Finset ℕ := {1, 2, 4, 8}
def counterexampleAM : Set ℕ := {1, 2, 4, 8, 13}
def counterexampleAMFin : Finset ℕ := {1, 2, 4, 8, 13}
def counterexampleH : Set ℤ := {-8, -6, 0, 1, 4}
def counterexampleHFin : Finset ℤ := {-8, -6, 0, 1, 4}
def counterexampleH2 : Set ℕ := {1, 3, 9, 10, 13}
def counterexampleH2Fin : Finset ℕ := {1, 3, 9, 10, 13}

/-- `{1, 2, 4, 8}` is finite. -/
lemma counterexampleP_finite : counterexampleP.Finite := by
  classical
  simp [counterexampleP]-- using (counterexamplePFin.finite_toSet)

/-- `{1, 2, 4, 8, 13}` is finite. -/
lemma counterexampleAM_finite : counterexampleAM.Finite := by
  classical
  simp [counterexampleAM]

/-- `{-8, -6, 0, 1, 4}` is finite. -/
lemma counterexampleH_finite : counterexampleH.Finite := by
  classical
  simp [counterexampleH]

/-- `{1, 3, 9, 10, 13}` is finite. -/
lemma counterexampleH2_finite : counterexampleH2.Finite := by
  classical
  simp [counterexampleH2]

/--
The set `{1, 2, 4, 8}` is a Sidon set.
-/
lemma counterexampleP_Sidon : IsSidon (counterexampleP : Set ℕ) := by
  classical

  have quad :
      ∀ (i₁ i₂ j₁ j₂ : {x // x ∈ counterexamplePFin}),
        i₁.1 + i₂.1 = j₁.1 + j₂.1 →
        (i₁.1 = j₁.1 ∧ i₂.1 = j₂.1) ∨ (i₁.1 = j₂.1 ∧ i₂.1 = j₁.1) := by
    decide

  have toSetOfA : ∀ {x}, x ∈ counterexampleP → x ∈ counterexamplePFin := by
    intro x hx
    simpa [counterexamplePFin, Set.mem_insert, Set.mem_singleton_iff] using hx

  intro i₁ i₂ j₁ j₂ hi₁ hi₂ hj₁ hj₂ hsum
  simpa using
    quad ⟨i₁, by simpa [Finset.mem_coe] using toSetOfA hi₁⟩
         ⟨i₂, by simpa [Finset.mem_coe] using toSetOfA hi₂⟩
         ⟨j₁, by simpa [Finset.mem_coe] using toSetOfA hj₁⟩
         ⟨j₂, by simpa [Finset.mem_coe] using toSetOfA hj₂⟩
         hsum

/--
The set `{1, 2, 4, 8, 13}` is a Sidon set.
-/
lemma counterexampleAM_Sidon : IsSidon (counterexampleAM : Set ℕ) := by
  classical

  have quad :
      ∀ (i₁ i₂ j₁ j₂ : {x // x ∈ counterexampleAMFin}),
        i₁.1 + i₂.1 = j₁.1 + j₂.1 →
        (i₁.1 = j₁.1 ∧ i₂.1 = j₂.1) ∨ (i₁.1 = j₂.1 ∧ i₂.1 = j₁.1) := by
    decide

  have toSetOfA : ∀ {x}, x ∈ counterexampleAM → x ∈ counterexampleAMFin := by
    intro x hx
    simpa [counterexampleAMFin, Set.mem_insert, Set.mem_singleton_iff] using hx

  intro i₁ i₂ j₁ j₂ hi₁ hi₂ hj₁ hj₂ hsum
  simpa using
    quad ⟨i₁, by simpa [Finset.mem_coe] using toSetOfA hi₁⟩
         ⟨i₂, by simpa [Finset.mem_coe] using toSetOfA hi₂⟩
         ⟨j₁, by simpa [Finset.mem_coe] using toSetOfA hj₁⟩
         ⟨j₂, by simpa [Finset.mem_coe] using toSetOfA hj₂⟩
         hsum

/--
The set `{-8, -6, 0, 1, 4}` is a Sidon set.
-/
lemma counterexampleH_Sidon : IsSidon (counterexampleH : Set ℤ) := by
  classical

  have quad :
      ∀ (i₁ i₂ j₁ j₂ : {x // x ∈ counterexampleHFin}),
        i₁.1 + i₂.1 = j₁.1 + j₂.1 →
        (i₁.1 = j₁.1 ∧ i₂.1 = j₂.1) ∨ (i₁.1 = j₂.1 ∧ i₂.1 = j₁.1) := by
    decide

  have toSetOfA : ∀ {x}, x ∈ counterexampleH → x ∈ counterexampleHFin := by
    intro x hx
    simpa [counterexampleHFin, Set.mem_insert, Set.mem_singleton_iff] using hx

  intro i₁ i₂ j₁ j₂ hi₁ hi₂ hj₁ hj₂ hsum
  simpa using
    quad ⟨i₁, by simpa [Finset.mem_coe] using toSetOfA hi₁⟩
         ⟨i₂, by simpa [Finset.mem_coe] using toSetOfA hi₂⟩
         ⟨j₁, by simpa [Finset.mem_coe] using toSetOfA hj₁⟩
         ⟨j₂, by simpa [Finset.mem_coe] using toSetOfA hj₂⟩
         hsum

/--
The set `{1, 3, 9, 10, 13}` is a Sidon set.
-/
lemma counterexampleH2_Sidon : IsSidon (counterexampleH2 : Set ℕ) := by
  classical

  have quad :
      ∀ (i₁ i₂ j₁ j₂ : {x // x ∈ counterexampleH2Fin}),
        i₁.1 + i₂.1 = j₁.1 + j₂.1 →
        (i₁.1 = j₁.1 ∧ i₂.1 = j₂.1) ∨ (i₁.1 = j₂.1 ∧ i₂.1 = j₁.1) := by
    decide

  have toSetOfA : ∀ {x}, x ∈ counterexampleH2 → x ∈ counterexampleH2Fin := by
    intro x hx
    simpa [counterexampleH2Fin, Set.mem_insert, Set.mem_singleton_iff] using hx

  intro i₁ i₂ j₁ j₂ hi₁ hi₂ hj₁ hj₂ hsum
  simpa using
    quad ⟨i₁, by simpa [Finset.mem_coe] using toSetOfA hi₁⟩
         ⟨i₂, by simpa [Finset.mem_coe] using toSetOfA hi₂⟩
         ⟨j₁, by simpa [Finset.mem_coe] using toSetOfA hj₁⟩
         ⟨j₂, by simpa [Finset.mem_coe] using toSetOfA hj₂⟩
         hsum


/--
`{1,2,4,8}` does not extend to a perfect difference set of order `p^2+p+1`
for any prime `p`.
-/
lemma counterexampleP_noExt
    : ∀ (B : Set ℤ) (p : ℕ),
        ¬ (Nat.Prime p ∧ (↑) '' counterexampleP ⊆ B
           ∧ IsPerfectDifferenceSetModulo B (p * p + p + 1)) := by
  intro B p h
  rcases h with ⟨hp, hsub, hPDS⟩
  have h1B : 1 ∈ B := hsub (by simp [counterexampleP])
  have h2B : 2 ∈ B := hsub (by simp [counterexampleP])
  have h4B : 4 ∈ B := hsub (by simp [counterexampleP])
  have h8B : 8 ∈ B := hsub (by simp [counterexampleP])
  exact no_pds_with_1_2_4_8_members (B := B) (p := p)
    hp h1B h2B h4B h8B hPDS

/--
The set `{1, 2, 4, 8, 13}` cannot be embedded in a perfect difference set
(modulo v for some nonzero v).
-/
lemma counterexampleAM_noExt :
    ∀ B v, ¬ (v ≠ 0 ∧ (↑) '' counterexampleAM ⊆ B ∧ IsPerfectDifferenceSetModulo B v) := by
  intro B v h
  rcases h with ⟨hvnz, hsub, hPDS⟩
  -- turn `v ≠ 0` into a typeclass
  haveI : NeZero v := ⟨hvnz⟩
  -- pull the five elements into `B` via the subset hypothesis
  have h1  : 1  ∈ B := hsub (by simp [counterexampleAM])
  have h2  : 2  ∈ B := hsub (by simp [counterexampleAM])
  have h4  : 4  ∈ B := hsub (by simp [counterexampleAM])
  have h8  : 8  ∈ B := hsub (by simp [counterexampleAM])
  have h13 : 13 ∈ B := hsub (by simp [counterexampleAM])
  -- contradict the PDS assumption using your lemma
  exact
    no_pds_with_1_2_4_8_13_members_false
      (h1 := h1) (h2 := h2) (h4 := h4) (h8 := h8) (h13 := h13) (hPDS := hPDS)

/--
The set `{-8, -6, 0, 1, 4}` cannot be embedded in a perfect difference set
(modulo v for some nonzero v).
-/
lemma counterexampleH_noExt :
    ∀ B v, ¬ (v ≠ 0 ∧ counterexampleH ⊆ B ∧ IsPerfectDifferenceSetModulo B v) := by
  intro B v h
  rcases h with ⟨hv, hsub, hPDS⟩
  -- Use `v ≠ 0` to get the typeclass instance needed by the lemma.
  haveI : NeZero v := ⟨hv⟩

  -- Pull the five memberships into `B` via the subset hypothesis.
  have hneg8 : (-8 : ℤ) ∈ B := hsub (by simp [counterexampleH])
  have hneg6 : (-6 : ℤ) ∈ B := hsub (by simp [counterexampleH])
  have h0    : (0 : ℤ) ∈ B := hsub (by simp [counterexampleH])
  have h1    : (1 : ℤ) ∈ B := hsub (by simp [counterexampleH])
  have h4    : (4 : ℤ) ∈ B := hsub (by simp [counterexampleH])

  -- Conclude by your combined contradiction lemma.
  exact
    no_pds_of_mem_neg8_neg6_0_1_4_autobounds
      (B := B) (v := v)
      (hPDS := hPDS)
      (hneg8 := hneg8) (hneg6 := hneg6)
      (h0 := h0) (h1 := h1) (h4 := h4)

/--
The set `{1, 3, 9, 10, 13}` cannot be embedded in a perfect difference set
(modulo v for some nonzero v).
-/
lemma counterexampleH2_noExt :
    ∀ B v, ¬ (v ≠ 0 ∧ (↑) '' counterexampleH2 ⊆ B ∧ IsPerfectDifferenceSetModulo B v) := by
  intro B v h
  rcases h with ⟨hv, hsub, hPDS⟩
  -- Use `v ≠ 0` to get the typeclass instance needed by the lemma.
  haveI : NeZero v := ⟨hv⟩

  -- Pull the five memberships into `B` via the subset hypothesis.
  have h1  : 1  ∈ B := hsub (by simp [counterexampleH2])
  have h3  : 3  ∈ B := hsub (by simp [counterexampleH2])
  have h9  : 9  ∈ B := hsub (by simp [counterexampleH2])
  have h10 : 10 ∈ B := hsub (by simp [counterexampleH2])
  have h13 : 13 ∈ B := hsub (by simp [counterexampleH2])

  -- Conclude by your combined contradiction lemma.
  exact
    no_pds_of_mem_1_3_9_10_13
      (B := B) (v := v)
      (hPDS := hPDS)
      (h1 := h1) (h3 := h3)
      (h9 := h9) (h10 := h10) (h13 := h13)

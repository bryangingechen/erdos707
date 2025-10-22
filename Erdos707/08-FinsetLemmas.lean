import Mathlib.Analysis.Normed.Ring.Lemmas
import Erdos707.«07-PDSGeometry»

/-- If a finite set `B : Set ℕ` has size `q + 1` and contains `1, 2, 4, 8`,
then `q ≥ 3`. -/
lemma q_ge_three_of_mem_1_2_4_8
    {B : Set ℤ} {q : ℕ}
    (hfin : B.Finite)
    (hcard : B.ncard = q + 1)
    (h1 : 1 ∈ B) (h2 : 2 ∈ B) (h4 : 4 ∈ B) (h8 : 8 ∈ B) :
    3 ≤ q := by
  classical
  let T : Finset ℤ := {1, 2, 4, 8}
  have hT_card : T.card = 4 := by simp [T]

  -- `T ⊆ hfin.toFinset`
  have hT_subset : T ⊆ hfin.toFinset := by
    intro x hx
    have hx_cases : x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 := by
      simpa [T, Finset.mem_insert, Finset.mem_singleton] using hx
    have hxB : x ∈ B := by
      rcases hx_cases with rfl | rfl | rfl | rfl
      · simpa using h1
      · simpa using h2
      · simpa using h4
      · simpa using h8
    simpa [Set.mem_toFinset] using hxB

  -- From the subset, deduce `4 ≤ (hfin.toFinset).card`
  have h4le_toFin : 4 ≤ (hfin.toFinset).card := by
    have := Finset.card_mono hT_subset
    simpa [hT_card] using this

  -- Bridge `ncard` and `toFinset.card`
  have hBcard : B.ncard = hfin.toFinset.card :=
    Set.ncard_eq_toFinset_card (α := ℤ) (s := B) (hs := hfin)

  -- Hence `4 ≤ B.ncard`
  have h4le_ncard : 4 ≤ B.ncard := by
    simpa [hBcard] using h4le_toFin

  -- And thus `4 ≤ q + 1`, i.e. `3 ≤ q`
  have : 4 ≤ q + 1 := by simpa [hcard] using h4le_ncard
  exact Nat.succ_le_succ_iff.mp this

/-- If a finite set `B : Set ℤ` has size `x` and contains `1`,
then `x ≥ 1`. -/
lemma x_ge_1_of_mem_1
    {B : Set ℤ} {x : ℕ}
    (hfin : B.Finite)
    (hcard : B.ncard = x)
    (h1 : 1 ∈ B) :
    1 ≤ x := by
  classical
  let T : Finset ℤ := {1}
  have hT_card : T.card = 1 := by simp [T]

  -- `T ⊆ hfin.toFinset`
  have hT_subset : T ⊆ hfin.toFinset := by
    intro x hx
    have hx_cases : x = 1 := by
      simpa [T, Finset.mem_insert, Finset.mem_singleton] using hx
    have hxB : x ∈ B := by
      rcases hx_cases with rfl
      · simpa using h1
    simpa [Set.mem_toFinset] using hxB

  -- From the subset, deduce `1 ≤ (hfin.toFinset).card`
  have h1le_toFin : 1 ≤ (hfin.toFinset).card := by
    have := Finset.card_mono hT_subset
    simpa [hT_card] using this

  -- Bridge `ncard` and `toFinset.card`
  have hBcard : B.ncard = hfin.toFinset.card :=
    Set.ncard_eq_toFinset_card (α := ℤ) (s := B) (hs := hfin)

  -- Hence `1 ≤ B.ncard`
  have h1le_ncard : 1 ≤ B.ncard := by
    simpa [hBcard] using h1le_toFin

  -- And thus `1 ≤ x`
  have : 1 ≤ x := by simpa [hcard] using h1le_ncard
  exact this

/-- If `4 ≤ v`, then `1` is not congruent to `2` modulo `v`. -/
lemma not_modEq_one_two_of_le_four {v : ℕ} (hv : 4 ≤ v) :
    ¬ (1 ≡ 2 [MOD v]) := by
  intro h
  -- From `4 ≤ v` we get `2 < v`
  have hbv : 2 < v := lt_of_lt_of_le (by decide : 2 < 4) hv
  -- `mod_ne_of_lt_chain` says `1 % v ≠ 2 % v`
  have hneq : 1 % v ≠ 2 % v :=
    mod_ne_of_lt_chain (a := 1) (b := 2) (v := v)
      (hab := by decide) (hbv := hbv)
  -- But `1 ≡ 2 [MOD v]` means `1 % v = 2 % v`
  have heq : 1 % v = 2 % v := by simpa [Nat.ModEq] using h
  exact hneq heq

/-- If `4 ≤ v`, then `1` is not congruent to `4` modulo `v`. -/
lemma not_modEq_one_four_of_le_four {v : ℕ} (hv : 4 ≤ v) :
    ¬ (1 ≡ 4 [MOD v]) := by
  intro h
  have hrem : 1 % v = 4 % v := by simpa [Nat.ModEq] using h
  -- Split into `v = 4` or `4 < v`.
  rcases lt_or_eq_of_le hv with hlt | rfl
  · -- `4 < v`: use `mod_ne_of_lt_chain` with `a=1`, `b=4`
    have : 1 % v ≠ 4 % v :=
      mod_ne_of_lt_chain (a := 1) (b := 4) (v := v)
        (hab := by decide) (hbv := hlt)
    exact this hrem
  · -- `v = 4`: remainders are `1` and `0`
    -- `simp` computes both remainders directly.
    simp at hrem

/-- If `4 ≤ v`, then `2` is not congruent to `4` modulo `v`. -/
lemma not_modEq_two_four_of_le_four {v : ℕ} (hv : 4 ≤ v) :
    ¬ (2 ≡ 4 [MOD v]) := by
  intro h
  have hrem : 2 % v = 4 % v := by simpa [Nat.ModEq] using h
  rcases lt_or_eq_of_le hv with hlt | rfl
  · -- `4 < v`: use `mod_ne_of_lt_chain` with `a=2`, `b=4`
    have : 2 % v ≠ 4 % v :=
      mod_ne_of_lt_chain (a := 2) (b := 4) (v := v)
        (hab := by decide) (hbv := hlt)
    exact this hrem
  · -- `v = 4`: remainders are `2` and `0`
    simp at hrem

/-- If `4 ≤ v`, then `1, 2, 4 : ZMod v` are pairwise distinct. -/
lemma one_two_four_pairwise_distinct_mod {v : ℕ} (hv : 4 ≤ v) :
    (1 : ZMod v) ≠ 2 ∧ (1 : ZMod v) ≠ 4 ∧ (2 : ZMod v) ≠ 4 := by
  -- (1 ≠ 2)
  have h12 : (1 : ZMod v) ≠ 2 := by
    intro h
    have h' : ((1 : ℕ) : ZMod v) = (2 : ℕ) := by simpa using h
    have : 1 ≡ 2 [MOD v] := (ZMod.natCast_eq_natCast_iff 1 2 v).1 h'
    exact (not_modEq_one_two_of_le_four hv) this
  -- (1 ≠ 4)
  have h14 : (1 : ZMod v) ≠ 4 := by
    intro h
    have h' : ((1 : ℕ) : ZMod v) = (4 : ℕ) := by simpa using h
    have : 1 ≡ 4 [MOD v] := (ZMod.natCast_eq_natCast_iff 1 4 v).1 h'
    exact (not_modEq_one_four_of_le_four hv) this
  -- (2 ≠ 4)
  have h24 : (2 : ZMod v) ≠ 4 := by
    intro h
    have h' : ((2 : ℕ) : ZMod v) = (4 : ℕ) := by simpa using h
    have : 2 ≡ 4 [MOD v] := (ZMod.natCast_eq_natCast_iff 2 4 v).1 h'
    exact (not_modEq_two_four_of_le_four hv) this
  exact ⟨h12, h14, h24⟩

/-- If `B` is a perfect difference set modulo `v`, `B` is finite of size `q+1`,
and `1,2,4,8 ∈ B`, then `q` is even.
From your ingredients, we first show `q % 2 = 0`. -/
lemma q_mod_two_eq_zero_of_pds_mem_1_2_4_8
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite)
    (hcard : B.ncard = q + 1)
    (h1 : 1 ∈ B) (h2 : 2 ∈ B) (h4 : 4 ∈ B) (h8 : 8 ∈ B) :
    q % 2 = 0 := by
  -- First, `q ≥ 3` from the 4 memberships.
  have hq_ge3 : 3 ≤ q :=
    q_ge_three_of_mem_1_2_4_8 (B := B) (q := q) hfin hcard h1 h2 h4 h8
  -- `v = q^2 + q + 1`
  have hv_eq : q * q + q + 1 = v :=
    IsPerfectDifferenceSetModulo.card_param_eq_succ
      (B := B) (v := v) (q := q) hPDS hfin hcard
  -- From `q ≥ 3`, we get `13 ≤ q^2 + q + 1`, hence `4 ≤ v` and `3 ≤ v`.
  have h9 : 9 ≤ q*q := by
    have := Nat.mul_le_mul hq_ge3 hq_ge3
    -- `3*3 ≤ q*q`
    simpa using this
  have h12 : 12 ≤ q*q + q := by
    -- `9 + 3 ≤ q*q + q`
    simpa using Nat.add_le_add h9 hq_ge3
  have hv_ge13 : 13 ≤ v := by
    -- `13 ≤ q*q + q + 1 = v`
    simpa [hv_eq] using Nat.succ_le_succ h12
  have hv4 : 4 ≤ v := le_trans (by decide : 4 ≤ 13) hv_ge13
  have hv3 : 3 ≤ v := le_trans (by decide : 3 ≤ 4) hv4
  -- Also `3 ≤ q+1` from `3 ≤ q`
  have hq3 : 3 ≤ q + 1 := le_trans hq_ge3 (Nat.le_succ _)

  -- Now split `q % 2` into `0` or `1` and rule out the `1` case.
  refine (Nat.mod_two_eq_zero_or_one q).elim (fun h0 => h0) (fun h1mod => ?_)
  -- If `q % 2 = 1`, your lemma forces an equality among `1,2,4 : ZMod v`.
  have hEq :=
    two_of_one_two_four_equal_mod_v_of_mem_1_2_4_8
      (B := B) (v := v) (q := q)
      hv3 hPDS hfin hcard hq3 h1mod h1 h2 h4 h8
  -- But for `4 ≤ v`, those three residues are pairwise distinct.
  have hpair := one_two_four_pairwise_distinct_mod (v := v) hv4
  rcases hpair with ⟨h12ne, h14ne, h24ne⟩
  rcases hEq with h12 | h14 | h24
  · exact (h12ne h12).elim
  · exact (h14ne h14).elim
  · exact (h24ne h24).elim

/-- If `B` is a perfect difference set modulo `v`, `B` is finite of size `q+1`,
and `1,2,4,8 ∈ B`, then `q` is even.  (Packaged as `Even q`.) -/
lemma q_even_of_pds_mem_1_2_4_8
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite)
    (hcard : B.ncard = q + 1)
    (h1 : 1 ∈ B) (h2 : 2 ∈ B) (h4 : 4 ∈ B) (h8 : 8 ∈ B) :
    Even q := by
  -- `Even q ↔ q % 2 = 0`
  exact (Nat.even_iff.mpr
    (q_mod_two_eq_zero_of_pds_mem_1_2_4_8
      (B := B) (v := v) (q := q) hPDS hfin hcard h1 h2 h4 h8))

/-- If `q` is prime and `3 ≤ q`, then `q` is *not* even. -/
lemma not_even_of_prime_of_three_le {q : ℕ}
    (hq : Nat.Prime q) (h3 : 3 ≤ q) : ¬ Even q := by
  -- If `q` were even, then `2 ∣ q`, so by primality we would have `q = 2`,
  -- contradicting `3 ≤ q`.
  intro hEven
  -- From evenness we get `2 ∣ q`.
  have h2dvd : 2 ∣ q := by
    rcases hEven with ⟨k, hk⟩
    exact ⟨k, by simp [hk, two_mul]⟩
  -- For a prime, any divisor is `1` or the number itself.
  have h2eq : 2 = q := by
    rcases (Nat.dvd_prime hq).1 h2dvd with h2eq1 | h2eq2
    · cases h2eq1 -- impossible: `2 = 1`
    · exact h2eq2
  -- But `3 ≤ q` implies `2 < q`, contradiction with `2 = q`.
  have hlt : 2 < q := Nat.lt_of_lt_of_le (by decide : 2 < 3) h3
  exact (ne_of_gt hlt) h2eq.symm

/-- If `p^2 + p + 1 = q^2 + q + 1`, then `p = q`. -/
lemma eq_of_sq_add_linear_succ_eq {p q : ℕ}
    (h : p * p + p + 1 = q * q + q + 1) : p = q := by
  -- cancel `+ 1`
  have h0 : p * p + p = q * q + q :=
    Nat.add_right_cancel (by simpa [Nat.add_assoc] using h)
  -- move to `ℤ`
  have hZ : (p : ℤ) * (p : ℤ) + p = (q : ℤ) * (q : ℤ) + q := by
    exact_mod_cast h0
  -- subtract and factor over `ℤ`
  have hz : (p : ℤ) * p + p - ((q : ℤ) * q + q) = 0 := by
    simpa using sub_eq_zero.mpr hZ
  have hfac : ((p : ℤ) - q) * ((p : ℤ) + q + 1) = 0 := by
    have hf :
        (p : ℤ) * p + p - ((q : ℤ) * q + q)
          = ((p : ℤ) - q) * ((p : ℤ) + q + 1) := by
      ring
    simpa [hf] using hz
  -- product zero ⇒ one factor zero
  rcases mul_eq_zero.mp hfac with hsub | hsum
  · -- `p - q = 0` ⇒ `p = q`
    exact Int.ofNat.inj (sub_eq_zero.mp hsub)
  · -- `(p : ℤ) + q + 1 = 0` is impossible for naturals
    have : 0 < (p : ℤ) + q + 1 := by
      have hnonneg : 0 ≤ (p : ℤ) + q :=
        add_nonneg (by exact_mod_cast (Nat.zero_le p))
                   (by exact_mod_cast (Nat.zero_le q))
      exact add_pos_of_nonneg_of_pos hnonneg (by decide : (0 : ℤ) < 1)
    -- turn the contradiction into the required goal
    cases (ne_of_gt this) hsum

/-- If `p` is prime and `1,2,4,8 ∈ B`, there is no perfect difference set modulo `p^2+p+1`. -/
lemma no_pds_with_1_2_4_8_members
    {B : Set ℤ} {p : ℕ}
    (hp : Nat.Prime p)
    (h1 : 1 ∈ B) (h2 : 2 ∈ B) (h4 : 4 ∈ B) (h8 : 8 ∈ B)
    (hPDS : IsPerfectDifferenceSetModulo B (p * p + p + 1)) :
    False := by
  -- Name the modulus and note it's nonzero: `v = (_)+1`.
  let v : ℕ := p * p + p + 1
  haveI : NeZero v := ⟨by
    simp [v, Nat.add_left_comm, Nat.add_assoc]
  ⟩

  -- Finite `B`.
  have hfin : B.Finite := IsPerfectDifferenceSetModulo.finite (v := v) hPDS

  -- Choose `q := #B - 1`, and record `#B = q + 1`.
  let q : ℕ := B.ncard - 1

  -- Use your lemma to get `1 ≤ B.ncard`.
  have hpos : 1 ≤ B.ncard := by
    have hx : 1 ≤ (B.ncard) :=
      x_ge_1_of_mem_1 (B := B) (x := B.ncard) hfin (by rfl) h1
    simpa using hx

  have hcard : B.ncard = q + 1 := by
    have := Nat.sub_add_cancel hpos
    simpa [q, Nat.add_comm] using this.symm

  -- 1) `{1,2,4,8} ⊆ B` forces `q` even.
  have hq_even : Even q :=
    q_even_of_pds_mem_1_2_4_8 (v := v) (q := q)
      hPDS hfin hcard h1 h2 h4 h8

  -- 2) Identify the modulus parameter: `q^2 + q + 1 = v = p^2 + p + 1`.
  have hparam : q*q + q + 1 = v :=
    IsPerfectDifferenceSetModulo.card_param_eq_succ
      (v := v) (q := q) hPDS hfin hcard

  -- 3) From `q^2+q+1 = p^2+p+1` we get `q = p`.
  have hqp : q = p := by
    have : p*p + p + 1 = q*q + q + 1 := by
      simpa [v, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc,
             Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
        using hparam.symm
    exact (eq_of_sq_add_linear_succ_eq this).symm

  -- 4) Use your lemma to get `3 ≤ q`.
  have hq3 : 3 ≤ q :=
    q_ge_three_of_mem_1_2_4_8 (B := B) (q := q) hfin hcard h1 h2 h4 h8

  -- 5) A prime ≥ 3 is not even; rewrite via `q = p`.
  have hq_prime : Nat.Prime q := by simpa [hqp] using hp
  have hnot : ¬ Even q := not_even_of_prime_of_three_le hq_prime hq3

  -- Contradiction: `Even q` and `¬ Even q`.
  exact hnot hq_even

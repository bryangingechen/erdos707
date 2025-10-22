import Erdos707.«10-PDSGeometryNoThreeDistinct»

/-- If a finite set `B : Set ℕ` has size `q + 1` and contains `-8, -6, 0, 1, 4`,
then `q ≥ 4`. -/
lemma q_ge_three_of_mem_hall
    {B : Set ℤ} {q : ℕ}
    (hfin : B.Finite)
    (hcard : B.ncard = q + 1)
    (hneg8 : (-8 : ℤ) ∈ B)
    (hneg6 : (-6 : ℤ) ∈ B)
    (h0 : (0 : ℤ) ∈ B)
    (h1 : (1 : ℤ) ∈ B)
    (h4 : (4 : ℤ) ∈ B) :
    4 ≤ q := by
  classical
  let T : Finset ℤ := {-8, -6, 0, 1, 4}
  have hT_card : T.card = 5 := by simp [T]

  -- `T ⊆ hfin.toFinset`
  have hT_subset : T ⊆ hfin.toFinset := by
    intro x hx
    have hx_cases : x = -8 ∨ x = -6 ∨ x = 0 ∨ x = 1 ∨ x = 4 := by
      simpa [T, Finset.mem_insert, Finset.mem_singleton] using hx
    have hxB : x ∈ B := by
      rcases hx_cases with rfl | rfl | rfl | rfl | rfl
      · simpa using hneg8
      · simpa using hneg6
      · simpa using h0
      · simpa using h1
      · simpa using h4
    simpa [Set.mem_toFinset] using hxB

  -- From the subset, deduce `5 ≤ (hfin.toFinset).card`
  have h5le_toFin : 5 ≤ (hfin.toFinset).card := by
    have := Finset.card_mono hT_subset
    simpa [hT_card] using this

  -- Bridge `ncard` and `toFinset.card`
  have hBcard : B.ncard = hfin.toFinset.card :=
    Set.ncard_eq_toFinset_card (α := ℤ) (s := B) (hs := hfin)

  -- Hence `5 ≤ B.ncard`
  have h4le_ncard : 5 ≤ B.ncard := by
    simpa [hBcard] using h5le_toFin

  -- And thus `5 ≤ q + 1`, i.e. `4 ≤ q`
  have : 5 ≤ q + 1 := by simpa [hcard] using h4le_ncard
  exact Nat.succ_le_succ_iff.mp this

/-- If `21 ≤ v`, then `0` is not congruent to `3` modulo `v`. -/
lemma not_modEq_zero_three_of_le_twentyone {v : ℕ} (hv : 21 ≤ v) :
    ¬ (0 ≡ 3 [MOD v]) := by
  intro h
  -- From `21 ≤ v` we get `3 < v`
  have hbv : 3 < v := lt_of_lt_of_le (by decide : 3 < 21) hv
  -- Distinct residues since `0 < 3 < v`
  have hneq : 0 % v ≠ 3 % v :=
    mod_ne_of_lt_chain (a := 0) (b := 3) (v := v)
      (hab := by decide) (hbv := hbv)
  -- But `0 ≡ 3 [MOD v]` means equal remainders
  have heq : 0 % v = 3 % v := by simpa [Nat.ModEq] using h
  exact hneq heq

/-- If `21 ≤ v`, then `0` is not congruent to `4` modulo `v`. -/
lemma not_modEq_zero_four_of_le_twentyone {v : ℕ} (hv : 21 ≤ v) :
    ¬ (0 ≡ 4 [MOD v]) := by
  intro h
  -- From `21 ≤ v` we get `4 < v`
  have hbv : 4 < v := lt_of_lt_of_le (by decide : 4 < 21) hv
  -- Distinct residues since `0 < 4 < v`
  have hneq : 0 % v ≠ 4 % v :=
    mod_ne_of_lt_chain (a := 0) (b := 4) (v := v)
      (hab := by decide) (hbv := hbv)
  -- But `0 ≡ 4 [MOD v]` means equal remainders
  have heq : 0 % v = 4 % v := by simpa [Nat.ModEq] using h
  exact hneq heq

/-- If `21 ≤ v`, then `3` is not congruent to `4` modulo `v`. -/
lemma not_modEq_three_four_of_le_twentyone {v : ℕ} (hv : 21 ≤ v) :
    ¬ (3 ≡ 4 [MOD v]) := by
  intro h
  -- From `21 ≤ v` we get `4 < v`
  have hbv : 4 < v := lt_of_lt_of_le (by decide : 4 < 21) hv
  -- Distinct residues since `3 < 4 < v`
  have hneq : 3 % v ≠ 4 % v :=
    mod_ne_of_lt_chain (a := 3) (b := 4) (v := v)
      (hab := by decide) (hbv := hbv)
  -- But `3 ≡ 4 [MOD v]` means equal remainders
  have heq : 3 % v = 4 % v := by simpa [Nat.ModEq] using h
  exact hneq heq

/-- Helper lemma for negation in addition groups like mod v. -/
lemma neg_eq_iff {α} [AddGroup α] (x y : α) : (-x = -y) ↔ (x = y) := by
  constructor
  · intro h
    -- negate both sides: -(-x) = -(-y) ⇒ x = y
    simpa [neg_neg] using congrArg (fun t : α => -t) h
  · intro h
    simp [h]

/-- Allows negation of modular inequalities. -/
lemma zmod_neg_ne_of_ne {v a b : ℕ}
    (h : (a : ZMod v) ≠ (b : ZMod v)) :
    (-(a : ZMod v)) ≠ (-(b : ZMod v)) := by
  intro hneg
  have : (a : ZMod v) = (b : ZMod v) := by
    -- negate both sides
    simpa [neg_neg] using congrArg (fun x : ZMod v => -x) hneg
  exact h this

/-- If `21 ≤ v`, then `(0 : ZMod v) ≠ (-3 : ZMod v)`. -/
lemma not_modEq_zero_neg_three_of_le_twentyone {v : ℕ} (hv : 21 ≤ v) :
    (0 : ZMod v) ≠ (-3 : ZMod v) := by
  classical
  -- 1) From your lemma: ¬ (0 ≡ 3 [MOD v])
  have h03_mod : ¬ (0 ≡ 3 [MOD v]) :=
    not_modEq_zero_three_of_le_twentyone (v := v) hv

  -- 2) Turn that into (0 : ZMod v) ≠ (3 : ZMod v) using the iff.
  have h03 : (0 : ZMod v) ≠ (3 : ZMod v) := by
    intro hEqZ
    -- Force the equality to the exact shape ↑0 = ↑3
    have hEqZ_natcast :
        ((0 : ℕ) : ZMod v) = ((3 : ℕ) : ZMod v) := by
      simpa using hEqZ
    -- Now apply your bridge lemma
    have : 0 ≡ 3 [MOD v] :=
      (ZMod.natCast_eq_natCast_iff (0) (3) (v)).1 hEqZ_natcast
    exact h03_mod this

  -- 3) Negation preserves inequality: from 0 ≠ 3 get 0 ≠ -3.
  intro h0eqm3
  have : (0 : ZMod v) = (3 : ZMod v) := by
    -- apply `-` to both sides of `0 = -3`
    simpa [neg_neg] using congrArg (fun x : ZMod v => -x) h0eqm3
  exact h03 this

/-- If `21 ≤ v`, then `(0 : ZMod v) ≠ (-4 : ZMod v)`. -/
lemma not_modEq_zero_neg_four_of_le_twentyone {v : ℕ} (hv : 21 ≤ v) :
    (0 : ZMod v) ≠ (-4 : ZMod v) := by
  -- From your lemma: ¬ (0 ≡ 4 [MOD v])
  have h04_mod : ¬ (0 ≡ 4 [MOD v]) :=
    not_modEq_zero_four_of_le_twentyone (v := v) hv

  -- Turn that into (0 : ZMod v) ≠ (4 : ZMod v) using the bridge iff.
  have h04 : (0 : ZMod v) ≠ (4 : ZMod v) := by
    intro hEqZ
    -- force the equality to the nat-cast shape ↑0 = ↑4
    have hEqZ_natcast :
        ((0 : ℕ) : ZMod v) = ((4 : ℕ) : ZMod v) := by simpa using hEqZ
    have : 0 ≡ 4 [MOD v] :=
      (ZMod.natCast_eq_natCast_iff 0 4 v).1 hEqZ_natcast
    exact h04_mod this

  -- Negation preserves inequality: from 0 ≠ 4 get 0 ≠ -4
  intro h0eqm4
  have : (0 : ZMod v) = (4 : ZMod v) := by
    -- negate both sides of `0 = -4`
    simpa [neg_neg] using congrArg (fun x : ZMod v => -x) h0eqm4
  exact h04 this

/-- If `21 ≤ v`, then `(-3 : ZMod v) ≠ (-4 : ZMod v)`. -/
lemma not_modEq_neg_three_neg_four_of_le_twentyone {v : ℕ} (hv : 21 ≤ v) :
    (-3 : ZMod v) ≠ (-4 : ZMod v) := by
  -- From your lemma: ¬ (3 ≡ 4 [MOD v])
  have h34_mod : ¬ (3 ≡ 4 [MOD v]) :=
    not_modEq_three_four_of_le_twentyone (v := v) hv

  -- Turn that into (3 : ZMod v) ≠ (4 : ZMod v) using the bridge iff.
  have h34 : (3 : ZMod v) ≠ (4 : ZMod v) := by
    intro hEqZ
    have hEqZ_natcast :
        ((3 : ℕ) : ZMod v) = ((4 : ℕ) : ZMod v) := by simpa using hEqZ
    have : 3 ≡ 4 [MOD v] :=
      (ZMod.natCast_eq_natCast_iff 3 4 v).1 hEqZ_natcast
    exact h34_mod this

  -- Negation preserves inequality: from -3 = -4 ⇒ 3 = 4, contradiction
  intro hneg
  have : (3 : ZMod v) = (4 : ZMod v) := by
    -- apply `-` to both sides of `-3 = -4`
    simpa [neg_neg] using congrArg (fun x : ZMod v => -x) hneg
  exact h34 this

/-- If `21 ≤ v`, then `0, -3, -4 : ZMod v` are pairwise distinct. -/
lemma distinct_zero_neg3_neg4_of_le_twentyone {v : ℕ} (hv : 21 ≤ v) :
    (0 : ZMod v) ≠ (-3 : ZMod v) ∧
    (0 : ZMod v) ≠ (-4 : ZMod v) ∧
    (-3 : ZMod v) ≠ (-4 : ZMod v) := by
  exact
    ⟨ not_modEq_zero_neg_three_of_le_twentyone (v := v) hv
    , not_modEq_zero_neg_four_of_le_twentyone (v := v) hv
    , not_modEq_neg_three_neg_four_of_le_twentyone (v := v) hv ⟩

/-- If a finite set `B : Set ℤ` has size `x` and contains `0`,
then `x ≥ 1`. -/
lemma x_ge_1_of_mem_0
    {B : Set ℤ} {x : ℕ}
    (hfin : B.Finite)
    (hcard : B.ncard = x)
    (h1 : 0 ∈ B) :
    1 ≤ x := by
  classical
  let T : Finset ℤ := {0}
  have hT_card : T.card = 1 := by simp [T]

  -- `T ⊆ hfin.toFinset`
  have hT_subset : T ⊆ hfin.toFinset := by
    intro x hx
    have hx_cases : x = 0 := by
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

/-- If `B` is a perfect difference set modulo `v`, `B` is finite with `#B = q+1`,
and `-8, -6, 0, 1, 4 ∈ B`, then `q` is even. -/
lemma q_even_of_pds_mem_neg8_neg6_0_1_4
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite)
    (hcard : B.ncard = q + 1)
    (hneg8 : (-8 : ℤ) ∈ B) (hneg6 : (-6 : ℤ) ∈ B)
    (h0 : (0 : ℤ) ∈ B) (h1mem : (1 : ℤ) ∈ B) (h4 : (4 : ℤ) ∈ B) :
    Even q := by
  classical
  -- From the membership pattern we know `4 ≤ q`.
  have hq4 : 4 ≤ q :=
    q_ge_three_of_mem_hall (B := B) (q := q) hfin hcard hneg8 hneg6 h0 h1mem h4

  -- From PDS and the size relation we have `v = q^2 + q + 1`.
  have hv_eq : q*q + q + 1 = v :=
    IsPerfectDifferenceSetModulo.card_param_eq_succ
      (B := B) (v := v) (q := q) hPDS hfin hcard

  -- Hence `21 ≤ v` (since `4 ≤ q`).
  have hv21 : 21 ≤ v :=
    twentyone_le_of_v_eq_qsq_add_q_add_one
      (q := q) (v := v) (hv := hv_eq.symm) (hq := hq4)

  -- Small bounds for the geometry lemma.
  have hv3 : 3 ≤ v := le_trans (by decide : 3 ≤ 21) hv21
  have hq3 : 3 ≤ q + 1 := by
    have : 2 ≤ q := le_trans (by decide : 2 ≤ 4) hq4
    exact Nat.succ_le_succ this

  -- When `21 ≤ v`, the residues 0, -3, -4 are pairwise distinct in `ZMod v`.
  have hdist := distinct_zero_neg3_neg4_of_le_twentyone (v := v) hv21
  have h0_ne_m3   : (0  : ZMod v) ≠ (-3 : ZMod v) := hdist.1
  have h0_ne_m4   : (0  : ZMod v) ≠ (-4 : ZMod v) := hdist.2.1
  have hm3_ne_m4  : (-3 : ZMod v) ≠ (-4 : ZMod v) := hdist.2.2

  -- Show `q % 2 = 0` by excluding the odd case via the “two-of-three equal” lemma.
  have hq_mod2_zero : q % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
    · exact hq0
    · have hdisj :=
        two_of_neg4_neg3_0_equal_mod_v_of_mem_neg8_neg6_0_1_4
          (B := B) (v := v) (q := q)
          hv3 hPDS hfin hcard hq3 (hq_odd := hq1)
          hneg8 hneg6 h0 h1mem h4
      rcases hdisj with hEq₁ | hEq₂ | hEq₃
      · exact (hm3_ne_m4 (by simpa using hEq₁.symm)).elim
      · exact (h0_ne_m4 (by simpa using hEq₂.symm)).elim
      · exact (h0_ne_m3 (by simpa using hEq₃.symm)).elim

  -- Convert `q % 2 = 0` to `Even q`.
  exact (Nat.even_iff.mpr hq_mod2_zero)

/-- Even-order consequence with global cardinalities:
If `2 ≤ q`, `q` is even, and there are exactly `q+1` absolute points,
then there exists a line all of whose points are absolute. -/
lemma exists_line_all_absPoints_of_order_even
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] [Fintype L]
    (C : Polarity P L)
    (q : ℕ)
    (horder : Configuration.ProjectivePlane.order P L = q)
    (hq_even : q % 2 = 0)
    (hAbsPts : (polarity_absolutePoints C).ncard = q + 1)
    (hq_ge2 : 2 ≤ q) :
  ∃ ℓ : L, ∀ p : P, p ∈ ℓ → p ∈ polarity_absolutePoints C := by
  classical
  -- A finite witness for the absolute-points set (subset of a finite type)
  have hFin : (polarity_absolutePoints C).Finite :=
    (Set.finite_univ : (Set.univ : Set P).Finite).subset (by intro x _; trivial)

  -- Work with the absolute-points finset coming from that witness
  let S : Finset P := hFin.toFinset

  -- First, turn `ncard` into `S.card`
  have h_ncard_eq_Scard :
      (polarity_absolutePoints C).ncard = S.card := by
    simpa [S] using ncard_toFinset (α := P) (S := polarity_absolutePoints C) (hS := hFin)

  -- Now rewrite your hypothesis to a `Finset.card` statement
  have hScard : S.card = q + 1 := by
    -- `hAbsPts : (polarity_absolutePoints C).ncard = q + 1`
    -- rewrite the left side using `h_ncard_eq_Scard`
    simpa [h_ncard_eq_Scard] using hAbsPts

  -- `q ≥ 2` ⇒ `S.card = q+1 ≥ 3`, hence certainly `≥ 2`
  have hScard_ge3 : 3 ≤ S.card := by
    have : 3 ≤ q + 1 := Nat.succ_le_succ hq_ge2
    simpa [hScard] using this
  have hScard_ge2 : 2 ≤ S.card :=
    le_trans (by decide : 2 ≤ 3) hScard_ge3

  -- From `2 ≤ S.card` we get `0 < S.card`, hence `S.Nonempty`.
  have hS_pos : 0 < S.card := lt_of_lt_of_le (by decide : 0 < 2) hScard_ge2
  have hS_nonempty : S.Nonempty := Finset.card_pos.mp hS_pos

  -- from `0 < S.card` get `S.Nonempty`, then pick `p₁ ∈ S`
  have hS_nonempty : S.Nonempty := Finset.card_pos.mp hS_pos
  rcases hS_nonempty with ⟨p₁, hp₁S⟩

  -- since `2 ≤ S.card`, we also have `1 < S.card`
  have h1lt : 1 < S.card := lt_of_lt_of_le (by decide : 1 < 2) hScard_ge2

  -- pick a second, distinct element `p₂ ∈ S`
  obtain ⟨p₂, hp₂S, hp₁_ne_hp₂⟩ :
      ∃ p₂, p₂ ∈ S ∧ p₂ ≠ p₁ :=
    S.exists_mem_ne h1lt p₁

  -- Unpack to set-membership: both are absolute points
  have hp₁_abs : p₁ ∈ polarity_absolutePoints C := (hFin.mem_toFinset).1 hp₁S
  have hp₂_abs : p₂ ∈ polarity_absolutePoints C := (hFin.mem_toFinset).1 hp₂S

  -- The line determined by p₁ and p₂
  let ℓ : L :=
    Configuration.HasLines.mkLine (P := P) (L := L) (p₁ := p₁) (p₂ := p₂)
      hp₁_ne_hp₂.symm

  -- Both points lie on that line (from the axiom)
  have hp₁ℓ : p₁ ∈ ℓ :=
    (Configuration.HasLines.mkLine_ax (p₁ := p₁) (p₂ := p₂)
      (h := hp₁_ne_hp₂.symm)).1
  have hp₂ℓ : p₂ ∈ ℓ :=
    (Configuration.HasLines.mkLine_ax (p₁ := p₁) (p₂ := p₂)
      (h := hp₁_ne_hp₂.symm)).2
  -- Now apply the 2⇒all lemma
  refine ⟨ℓ, ?_⟩
  intro p hpℓ
  have hall :=
    all_points_on_line_abs_of_two_absPoints_of_order_even
      (C := C) (q := q) (horder := horder) (hq_even := hq_even) (hAbsPts := hAbsPts)
      (ℓ := ℓ) (p₁ := p₁) (p₂ := p₂)
      (hp₁_abs := hp₁_abs) (hp₂_abs := hp₂_abs)
      (hp₁ℓ := hp₁ℓ) (hp₂ℓ := hp₂ℓ) (hp₁_ne_hp₂ := hp₁_ne_hp₂.symm)
  exact hall p hpℓ

/-- If `2 ≤ q`, `q` is even, and there are exactly `q+1` absolute points, then
there exists a line that contains **all** absolute points. -/
lemma exists_line_containing_all_absPoints_of_order_even
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] [Fintype L] [Finite P] [Finite L]
    (C : Polarity P L)
    (q : ℕ)
    (horder : Configuration.ProjectivePlane.order P L = q)
    (hq_even : q % 2 = 0)
    (hAbsPts : (polarity_absolutePoints C).ncard = q + 1)
    (hq_ge2 : 2 ≤ q) :
  ∃ ℓ : L, polarity_absolutePoints C ⊆ {p : P | p ∈ ℓ} := by
  classical
  -- 1) pick a line all of whose points are absolute
  obtain ⟨ℓ, hall⟩ :=
    exists_line_all_absPoints_of_order_even
      (C := C) (q := q) (horder := horder) (hq_even := hq_even)
      (hAbsPts := hAbsPts) (hq_ge2 := hq_ge2)

  -- We'll show equality of sets by two inclusions; we already have `{p | p ∈ ℓ} ⊆ abs` via `hall`.
  -- Define `Sℓ := {p | p ∈ ℓ}` as a set of points.
  let Sℓ : Set P := {p : P | p ∈ ℓ}

  -- (i) `Sℓ ⊆ absolutePoints`
  have h₁ : Sℓ ⊆ polarity_absolutePoints C := by
    intro p hp
    exact hall p hp

  -- (ii) Cardinalities match: `#Sℓ = q+1 = #(absolutePoints)`
  -- Use your `pointCount_eq` and the usual identification `pointCount P ℓ = (Sℓ).ncard`.
  have hSℓ_card : Sℓ.ncard = q + 1 := by
    simpa [horder] using (Configuration.ProjectivePlane.pointCount_eq (P := P) (L := L) (l := ℓ))

  -- Since `Sℓ ⊆ absolutePoints` and both have the same finite cardinality, they are equal.
  have h_eq : Sℓ = polarity_absolutePoints C := by
    apply Set.Subset.antisymm
    · exact h₁
    · -- show `abs ⊆ Sℓ`
      intro x hx_abs
      by_contra hx_not
      -- `Sℓ ⊆ abs \ {x}`
      have h_sub : Sℓ ⊆ (polarity_absolutePoints C \ {x}) := by
        intro y hyℓ
        refine And.intro (h₁ hyℓ) ?_
        -- `y ≠ x` since `x ∉ Sℓ`
        have : y ≠ x := by
          intro h; subst h; exact hx_not hyℓ
        simp [Set.mem_singleton_iff, this]
      -- cardinalities: `Sℓ.ncard ≤ (abs \ {x}).ncard`
      have h_le : Sℓ.ncard ≤ (polarity_absolutePoints C \ {x}).ncard :=
        Set.ncard_mono h_sub
      -- compute `ncard (abs \ {x}) = q`
      have h_fin_abs : (polarity_absolutePoints C).Finite :=
        (Set.finite_univ : (Set.univ : Set P).Finite).subset (by intro _ _; trivial)
      -- `x ∈ abs` so removing `x` drops the count by exactly 1
      have h_diff :
          (polarity_absolutePoints C \ {x}).ncard = q := by
        -- first: (abs \ {x}).ncard + 1 = abs.ncard
        have hx_add :
            (polarity_absolutePoints C \ {x}).ncard + 1
              = (polarity_absolutePoints C).ncard := by
          -- your lemma:
          simpa using
            (Set.ncard_diff_singleton_add_one
              (s := polarity_absolutePoints C) (a := x) (h := hx_abs))
        -- now cancel the +1 using succ-injectivity
        -- since `n + 1 = succ n`
        have hx_succ :
            ((polarity_absolutePoints C \ {x}).ncard).succ = (q).succ := by
          simpa [Nat.succ_eq_add_one, hAbsPts] using hx_add
        exact Nat.succ.inj hx_succ
      -- contradiction with `Sℓ.ncard = q+1`
      have : q + 1 ≤ q := by
        simp [hSℓ_card, h_diff] at h_le
      exact Nat.not_succ_le_self q this

  -- Return the line and the (now trivial) inclusion
  refine ⟨ℓ, ?_⟩
  -- rewrite the goal using `h_eq : Sℓ = polarity_absolutePoints C`
  have : polarity_absolutePoints C ⊆ Sℓ := by
    simp [h_eq]
  simpa [Sℓ] using this

/-- If `2 ≤ q`, `q` is even, and there are exactly `q+1` absolute points, then:
whenever `ℓ` contains two distinct absolute points `p₁, p₂`, **every**
absolute point lies on `ℓ`. -/
lemma absPoint_mem_line_of_two_absPoints_of_order_even
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] [Fintype L] [Finite P] [Finite L]
    (C : Polarity P L)
    (q : ℕ)
    (horder : Configuration.ProjectivePlane.order P L = q)
    (hq_even : q % 2 = 0)
    (hAbsPts : (polarity_absolutePoints C).ncard = q + 1)
    (hq_ge2 : 2 ≤ q)
    {ℓ : L} {p p₁ p₂ : P}
    (hp₁_abs : p₁ ∈ polarity_absolutePoints C)
    (hp₂_abs : p₂ ∈ polarity_absolutePoints C)
    (hp₁ℓ : p₁ ∈ ℓ) (hp₂ℓ : p₂ ∈ ℓ)
    (hp₁_ne_hp₂ : p₁ ≠ p₂)
    (hp_abs : p ∈ polarity_absolutePoints C) :
    p ∈ ℓ := by
  classical
  -- 1) A line containing *all* absolute points
  obtain ⟨ℓ₀, hAbs_sub_ℓ₀⟩ :=
    exists_line_containing_all_absPoints_of_order_even
      (C := C) (q := q) (horder := horder) (hq_even := hq_even)
      (hAbsPts := hAbsPts) (hq_ge2 := hq_ge2)
  -- 2) Every point of `ℓ` is absolute (since `ℓ` has two distinct absolute points)
  have hall_on_ℓ :
      ∀ x : P, x ∈ ℓ → x ∈ polarity_absolutePoints C :=
    all_points_on_line_abs_of_two_absPoints_of_order_even
      (C := C) (q := q) (horder := horder) (hq_even := hq_even) (hAbsPts := hAbsPts)
      (ℓ := ℓ) (p₁ := p₁) (p₂ := p₂)
      (hp₁_abs := hp₁_abs) (hp₂_abs := hp₂_abs)
      (hp₁ℓ := hp₁ℓ) (hp₂ℓ := hp₂ℓ) (hp₁_ne_hp₂ := hp₁_ne_hp₂)

  -- 3) Regard the point sets of `ℓ` and `ℓ₀` as actual `Set P`
  let Sℓ  : Set P := {x | x ∈ ℓ}
  let Sℓ₀ : Set P := {x | x ∈ ℓ₀}

  -- `Sℓ ⊆ abs` and `abs ⊆ Sℓ₀` ⇒ `Sℓ ⊆ Sℓ₀`
  have h_sub : Sℓ ⊆ Sℓ₀ := by
    intro x hx
    exact hAbs_sub_ℓ₀ (hall_on_ℓ x hx)

  -- 4) Both lines have `q+1` points (by `pointCount_eq`)
  have h_card_ℓ  : Sℓ.ncard  = q + 1 := by
    simpa [horder] using (Configuration.ProjectivePlane.pointCount_eq (P := P) (L := L) (l := ℓ))
  have h_card_ℓ₀ : Sℓ₀.ncard = q + 1 := by
    simpa [horder] using (Configuration.ProjectivePlane.pointCount_eq (P := P) (L := L) (l := ℓ₀))

  -- 5) From `Sℓ ⊆ Sℓ₀` and equal finite cardinalities, we get `Sℓ = Sℓ₀`
  have h_eq : Sℓ = Sℓ₀ := by
    apply Set.Subset.antisymm
    · exact h_sub
    · -- `Sℓ₀ ⊆ Sℓ` by a standard `ncard` contradiction if not
      intro x hxℓ₀
      by_contra hx_not
      -- Then `Sℓ ⊆ Sℓ₀ \ {x}`
      have h_sub' : Sℓ ⊆ (Sℓ₀ \ {x}) := by
        intro y hyℓ
        refine And.intro (h_sub hyℓ) ?_
        have : y ≠ x := by intro h; subst h; exact hx_not hyℓ
        simp [Set.mem_singleton_iff, this]
      -- Compare cards: `Sℓ.ncard ≤ (Sℓ₀ \ {x}).ncard = q`
      have h_le : Sℓ.ncard ≤ (Sℓ₀ \ {x}).ncard := Set.ncard_mono h_sub'
      -- compute `(Sℓ₀ \ {x}).ncard = q` from `h_card_ℓ₀`
      have hx_add :
          (Sℓ₀ \ {x}).ncard + 1 = Sℓ₀.ncard :=
        Set.ncard_diff_singleton_add_one
          (s := Sℓ₀) (a := x) (h := hxℓ₀)
      have hx_succ :
          ((Sℓ₀ \ {x}).ncard).succ = (q).succ := by
        simpa [Nat.succ_eq_add_one, h_card_ℓ₀] using hx_add
      have h_diff : (Sℓ₀ \ {x}).ncard = q := Nat.succ.inj hx_succ
      -- contradiction with `Sℓ.ncard = q+1`
      have : q + 1 ≤ q := by simp [h_card_ℓ, h_diff] at h_le
      exact Nat.not_succ_le_self q this

  -- 6) Any absolute point lies on `ℓ₀`, hence (by `h_eq`) on `ℓ`
  have hp_on_ℓ₀ : p ∈ ℓ₀ := hAbs_sub_ℓ₀ hp_abs
  -- rewrite the goal via `h_eq`
  have : p ∈ Sℓ := by simpa [h_eq] using hp_on_ℓ₀
  simpa [Sℓ] using this

/-- If `B` is a PDS modulo `v`, `B` is finite with `#B = q+1`, `q` is even,
and `-8, -6, 0, 1, 4 ∈ B`, then `(6 : ZMod v)` lies on the line `pdsLine B v 0`. -/
lemma six_on_line_zero_of_two_abs_on_line_neg4_even
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hv3 : 3 ≤ v)
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite)
    (hcard : B.ncard = q + 1)
    (hq3 : 3 ≤ q + 1)
    (hq_even : q % 2 = 0)
    (hneg8 : (-8 : ℤ) ∈ B) (hneg6 : (-6 : ℤ) ∈ B)
    (h0 : (0 : ℤ) ∈ B) (h1 : (1 : ℤ) ∈ B) (h4 : (4 : ℤ) ∈ B) :
    (6 : ZMod v) ∈ pdsLine B v 0 := by
  classical
  -- Put the PDS plane structure in scope
  letI : Membership (ZMod v) (ZMod v) := pdsMembershipFlipped B v
  letI : Configuration.ProjectivePlane (ZMod v) (ZMod v) :=
    pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3

  ------------------------------------------------------------------------------
  -- (1) Absolute points: from `-8,-6,0,4 ∈ B` we get `-4,-3,0,2` are absolute
  ------------------------------------------------------------------------------
  have ⟨hAbs_m4, hAbs_m3, hAbs_0, hAbs_2⟩ :=
    abs_neg4_neg3_0_2_of_mem_neg8_neg6_0_4
      (B := B) (v := v) (q := q)
      hv3 hPDS hfin hcard hq3 hneg8 hneg6 h0 h4

  ------------------------------------------------------------------------------
  -- (2) Collinearity: from `0,1,4 ∈ B` we get `-4,-3,0` lie on `ℓ := pdsLine (-4)`
  ------------------------------------------------------------------------------
  have ⟨hℓ_m4, hℓ_m3, hℓ_0⟩ :=
    neg4_neg3_0_mem_pdsLine_neg4_of_mem (B := B) (v := v) h0 h1 h4
  let ℓ : ZMod v := (-4 : ZMod v)

  ------------------------------------------------------------------------------
  -- (3) Plane order and absolute-point count
  ------------------------------------------------------------------------------
  -- Order is `q`
  have horder :
      Configuration.ProjectivePlane.order (ZMod v) (ZMod v) = q :=
    pdsProjectivePlane_order_eq (B := B) (v := v) (q := q)
      hv3 hPDS hfin hcard hq3

  -- In PDS geometry (neg polarity), there are exactly `q+1` absolute points.
  -- (This uses `v % 2 = 1`, which holds for PDS parameters.)
  have hodd_v : v % 2 = 1 :=
    IsPerfectDifferenceSetModulo.mod_two_eq_one (B := B) (v := v) (q := q)
      hPDS hfin hcard
  have hAbsPtsCard :
      (polarity_absolutePoints
        (pdsNegPolarity (B := B) (v := v) (q := q)
            hv3 hPDS hfin hcard hq3)).ncard = q + 1 :=
    ncard_absolutePoints_pdsNegPolarity
      (B := B) (v := v) (q := q) hv3 hodd_v hPDS hfin hcard hq3

  -- From `3 ≤ q+1` we get `2 ≤ q`
  have hq_ge2 : 2 ≤ q := by
    -- `Nat.succ_le_succ_iff` on `3 ≤ q+1` gives `2 ≤ q`
    simpa using (Nat.succ_le_succ_iff.mp hq3)

  ------------------------------------------------------------------------------
  -- (4) Distinctness of the two absolute points on ℓ: need `(-4) ≠ 0` in `ZMod v`
  ------------------------------------------------------------------------------
  -- From membership pattern we can ensure `q ≥ 4`, hence `v = q^2+q+1 ≥ 21`,
  -- so `0, -3, -4` are pairwise distinct mod `v`.
  have hq4 : 4 ≤ q :=
    q_ge_three_of_mem_hall (B := B) (q := q) hfin hcard hneg8 hneg6 h0 h1 h4
  have hv_eq : q*q + q + 1 = v :=
    IsPerfectDifferenceSetModulo.card_param_eq_succ (B := B) (v := v) (q := q)
      hPDS hfin hcard
  have hv21 : 21 ≤ v :=
    twentyone_le_of_v_eq_qsq_add_q_add_one (q := q) (v := v)
      (hv := hv_eq.symm) (hq := hq4)
  have h0_ne_m4 : (0 : ZMod v) ≠ (-4 : ZMod v) :=
    (distinct_zero_neg3_neg4_of_le_twentyone (v := v) hv21).2.1
  have h_m4_ne_0 : (-4 : ZMod v) ≠ (0 : ZMod v) := by
    simpa [ne_comm] using h0_ne_m4

  ------------------------------------------------------------------------------
  -- (5) Use the even-order lemma: every absolute point lies on ℓ
  --     once two distinct absolutes `-4` and `0` lie on ℓ.
  ------------------------------------------------------------------------------
  have h2_on_ℓ :
      (2 : ZMod v) ∈ pdsLine B v ℓ :=
    absPoint_mem_line_of_two_absPoints_of_order_even
      (P := ZMod v) (L := ZMod v)
      (C := pdsNegPolarity (B := B) (v := v) (q := q)
              hv3 hPDS hfin hcard hq3)
      (q := q)
      horder hq_even hAbsPtsCard hq_ge2
      (ℓ := ℓ) (p := (2 : ZMod v)) (p₁ := (-4 : ZMod v)) (p₂ := (0 : ZMod v))
      (hp₁_abs := hAbs_m4) (hp₂_abs := hAbs_0)
      (hp₁ℓ := by simpa using hℓ_m4)
      (hp₂ℓ := by simpa using hℓ_0)
      (hp₁_ne_hp₂ := h_m4_ne_0)
      (hp_abs := hAbs_2)

  ------------------------------------------------------------------------------
  -- (6) Translate from ℓ = -4 to 0: `2 ∈ line(-4)` ⇒ `6 ∈ line(0)`
  ------------------------------------------------------------------------------
  have h6_on0 : (6 : ZMod v) ∈ pdsLine B v 0 :=
    two_on_line_neg4_implies_six_on_line_zero (B := B) (v := v) h2_on_ℓ
  simpa using h6_on0

lemma exists_b_of_on_line_zero
    {B : Set ℤ} {v : ℕ} {s : ZMod v}
    (h : s ∈ pdsLine B v 0) :
    ∃ b ∈ B, s = (b : ZMod v) := by
  classical
  rcases (mem_pdsLine_iff_sub_coe_mem B v s 0).mp h with ⟨b, hbB, hs⟩
  exact ⟨b, hbB, by simpa [sub_eq_add_neg] using hs⟩

/-- If `B` is a PDS modulo `v`, `B` is finite with `#B = q+1`, `q` is even,
and `-8, -6, 0, 1, 4 ∈ B`, then we get a contradiction. -/
lemma no_pds_even_q_of_mem_neg8_neg6_0_1_4
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hv3 : 3 ≤ v)
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite)
    (hcard : B.ncard = q + 1)
    (hq3 : 3 ≤ q + 1)
    (hq_even : q % 2 = 0)
    (hneg8 : (-8 : ℤ) ∈ B) (hneg6 : (-6 : ℤ) ∈ B)
    (h0 : (0 : ℤ) ∈ B) (h1 : (1 : ℤ) ∈ B) (h4 : (4 : ℤ) ∈ B) :
    False := by
  classical
  -- From the even-order line lemma, 6 lies on the 0-line.
  have h6_on0 : (6 : ZMod v) ∈ pdsLine B v 0 :=
    six_on_line_zero_of_two_abs_on_line_neg4_even
      (B := B) (v := v) (q := q)
      hv3 hPDS hfin hcard hq3 hq_even hneg8 hneg6 h0 h1 h4
  -- Membership on the 0-line gives a representing `b ∈ B` for 6.
  rcases exists_b_of_on_line_zero (s := 6) (B := B) (v := v) h6_on0 with ⟨b, hbB, h6eq⟩
  -- But having -6, 0 ∈ B and a representative for 6 contradicts PDS.
  exact
    not_pds_of_mem_neg6_0_and_rep6
      (B := B) (v := v) hPDS hneg6 h0 ⟨b, hbB, h6eq⟩

/-- If `B` is a PDS modulo `v` and `-8,-6,0,1,4 ∈ B`, then contradiction.
This version *derives* the needed bounds `3 ≤ v` and `3 ≤ q+1` using the
three helper lemmas you provided. -/
lemma no_pds_of_mem_neg8_neg6_0_1_4_autobounds
    {B : Set ℤ} {v : ℕ} [NeZero v]
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hneg8 : (-8 : ℤ) ∈ B) (hneg6 : (-6 : ℤ) ∈ B)
    (h0 : (0 : ℤ) ∈ B) (h1 : (1 : ℤ) ∈ B) (h4 : (4 : ℤ) ∈ B) :
    False := by
  -- Finite from PDS
  have hfin : B.Finite := IsPerfectDifferenceSetModulo.finite (B := B) (v := v) (h := hPDS)

  -- Let q := #B - 1, and get `#B = q+1`
  let q : ℕ := B.ncard - 1
  -- From `0 ∈ B`, we know `1 ≤ #B`, so `#B = q+1`.
  have hpos : 1 ≤ B.ncard :=
    x_ge_1_of_mem_0 (B := B) (x := B.ncard) (hfin := hfin) (hcard := rfl) (h1 := h0)
  have hcard : B.ncard = q + 1 := by
    have hpos' : 0 < B.ncard := Nat.lt_of_lt_of_le (Nat.succ_pos 0) hpos
    simpa [q, Nat.succ_eq_add_one] using (Nat.succ_pred_eq_of_pos hpos').symm

  -- q is even (your parity lemma)
  have hq_even' : Even q :=
    q_even_of_pds_mem_neg8_neg6_0_1_4
      (B := B) (v := v) (q := q)
      (hPDS := hPDS) (hfin := hfin) (hcard := hcard)
      (hneg8 := hneg8) (hneg6 := hneg6) (h0 := h0) (h1mem := h1) (h4 := h4)
  -- Convert to `q % 2 = 0`
  have hq_even : q % 2 = 0 := by
    rcases hq_even' with ⟨k, hk⟩
    have : 2 ∣ q := ⟨k, by simp [two_mul, hk]⟩
    exact Nat.mod_eq_zero_of_dvd this

  -- Lower bound on q from your counting lemma on members
  have hq_ge4 : 4 ≤ q :=
    q_ge_three_of_mem_hall
      (B := B) (q := q)
      (hfin := hfin) (hcard := hcard)
      (hneg8 := hneg8) (hneg6 := hneg6) (h0 := h0) (h1 := h1) (h4 := h4)

  -- From 4 ≤ q get 2 ≤ q
  have h2q : 2 ≤ q := le_trans (by decide : 2 ≤ 4) hq_ge4

  -- Hence 3 ≤ q+1
  have hq3 : 3 ≤ q + 1 := Nat.succ_le_succ h2q

  -- Identify `v = q^2 + q + 1` from your cardinality-param lemma
  have hv_eq : q*q + q + 1 = v :=
    IsPerfectDifferenceSetModulo.card_param_eq_succ
      (B := B) (v := v) (q := q) (h := hPDS) (hfin := hfin) (hcard := hcard)

  -- From `4 ≤ q`, deduce `21 ≤ v`, hence `3 ≤ v`
  have hv21 : 21 ≤ v :=
    twentyone_le_of_v_eq_qsq_add_q_add_one (hv := hv_eq.symm) (hq := hq_ge4)
  have hv3  : 3 ≤ v := le_trans (by decide : 3 ≤ 21) hv21

  -- Conclude by your “even q ⇒ contradiction” lemma
  exact
    no_pds_even_q_of_mem_neg8_neg6_0_1_4
      (B := B) (v := v) (q := q)
      (hv3 := hv3) (hPDS := hPDS) (hfin := hfin) (hcard := hcard)
      (hq3 := hq3) (hq_even := hq_even)
      (hneg8 := hneg8) (hneg6 := hneg6)
      (h0 := h0) (h1 := h1) (h4 := h4)

/-- Translating a perfect difference set by an integer preserves the property. -/
lemma IsPerfectDifferenceSetModulo.translate_right
    {B : Set ℤ} {v : ℕ} (h : IsPerfectDifferenceSetModulo B v) (c : ℤ) :
    IsPerfectDifferenceSetModulo ((fun x : ℤ => x + c) '' B) v := by
  classical
  -- Abbreviations
  let A  : Set (ℤ × ℤ) := B.offDiag
  let A' : Set (ℤ × ℤ) := ((fun x : ℤ => x + c) '' B).offDiag
  let f  : ℤ × ℤ → ZMod v := fun p => (p.1 - p.2 : ZMod v)

  -- `h` is the original bijection statement on `A` to `{x | x ≠ 0}`
  rcases h with ⟨h_maps, h_inj, h_surj⟩

  -- We’ll show `BijOn f A' {x | x ≠ 0}` by giving the three fields.
  refine ⟨?maps, ?inj, ?surj⟩

  -- 1) MapsTo: `f` sends `A'` into `{x | x ≠ 0}`
  · intro p hp
    -- A' membership, but you've (likely) simplified image-membership to preimage form
    obtain ⟨hp1, hp2, hpne⟩ :=
      (by simpa [A', Set.offDiag, Set.mem_setOf] using hp)
      -- here `hp1 : p.1 - c ∈ B` and `hp2 : p.2 - c ∈ B`

    -- name the canonical preimages
    set a : ℤ := p.1 - c with ha_def
    set b : ℤ := p.2 - c with hb_def

    have haB : a ∈ B := by simpa [ha_def] using hp1
    have hbB : b ∈ B := by simpa [hb_def] using hp2

    -- equalities cancelling the translate
    have h1 : a + c = p.1 := by
      -- (p.1 - c) + c = p.1
      simp [ha_def, sub_eq_add_neg]
    have h2 : b + c = p.2 := by
      simp [hb_def, sub_eq_add_neg]

    -- if a=b then (a+c)=(b+c), hence p.1=p.2, contradicting `hpne`
    have hne_ab : a ≠ b := by
      intro h
      -- from `a = b` get `(a + c) = (b + c)`
      have habc : a + c = b + c := by simp [h]
      -- rewrite to `p.1 = p.2` using `h1 : a + c = p.1` and `h2 : b + c = p.2`
      have h12 : p.1 = p.2 := by simpa [h1, h2] using habc
      exact hpne h12

    -- back in the original offDiag
    have hA : (a, b) ∈ A := by
      simpa [A, Set.offDiag, Set.mem_setOf] using And.intro haB (And.intro hbB hne_ab)

    -- relate `f p` to `f (a,b)` and use the original MapsTo
    have hfp_eq : f p = f (a + c, b + c) := by
      rcases p with ⟨p1, p2⟩
      simp [f, h1, h2]

    have hcancel : f (a + c, b + c) = f (a, b) := by
      dsimp [f]
      -- goal: ↑(a + c) - ↑(b + c) = ↑a - ↑b
      calc
        (↑(a + c) - ↑(b + c) : ZMod v)
            = ((↑a + ↑c) - (↑b + ↑c)) := by
                simp [Int.cast_add]
        _   = (↑a - ↑b) := by
                abel_nf

    -- Now close the MapsTo goal:
    have hAB : f (a, b) ∈ {x : ZMod v | x ≠ 0} := h_maps hA
    -- We already have:
    -- hfp_eq   : f p = f (a + c, b + c)
    -- hcancel  : f (a + c, b + c) = f (a, b)
    -- hAB      : f (a, b) ∈ {x | x ≠ 0}  i.e.  f (a, b) ≠ 0

    -- Step 1: move the `≠ 0` fact back to `f p`
    have hrewrite : f p = f (a, b) := hfp_eq.trans hcancel
    have hfp_ne : f p ≠ 0 := by
      simpa [hrewrite] using hAB  -- now `hfp_ne : f p ≠ 0`

    -- Step 2: unfold `f` at `p` to reach the goal `¬ (↑p.1 - ↑p.2) = 0`
    simpa [f] using hfp_ne

  -- 2) Injective on `A'`
  · intro p₁ hp₁ p₂ hp₂ hfeq
    -- unpack membership in the translated offDiag into preimage form
    obtain ⟨hp₁₁, hp₁₂, hp₁ne⟩ :=
      (by simpa [A', Set.offDiag, Set.mem_setOf] using hp₁)
    obtain ⟨hp₂₁, hp₂₂, hp₂ne⟩ :=
      (by simpa [A', Set.offDiag, Set.mem_setOf] using hp₂)
    -- where:
    -- hp₁₁ : p₁.1 - c ∈ B,  hp₁₂ : p₁.2 - c ∈ B
    -- hp₂₁ : p₂.1 - c ∈ B,  hp₂₂ : p₂.2 - c ∈ B

    -- choose canonical preimages
    classical
    set a₁ : ℤ := p₁.1 - c with ha₁def
    set b₁ : ℤ := p₁.2 - c with hb₁def
    set a₂ : ℤ := p₂.1 - c with ha₂def
    set b₂ : ℤ := p₂.2 - c with hb₂def

    have ha₁B : a₁ ∈ B := by simpa [ha₁def] using hp₁₁
    have hb₁B : b₁ ∈ B := by simpa [hb₁def] using hp₁₂
    have ha₂B : a₂ ∈ B := by simpa [ha₂def] using hp₂₁
    have hb₂B : b₂ ∈ B := by simpa [hb₂def] using hp₂₂

    -- undo the translate on coordinates
    have ha₁c : a₁ + c = p₁.1 := by simp [ha₁def, sub_eq_add_neg]
    have hb₁c : b₁ + c = p₁.2 := by simp [hb₁def, sub_eq_add_neg]
    have ha₂c : a₂ + c = p₂.1 := by simp [ha₂def, sub_eq_add_neg]
    have hb₂c : b₂ + c = p₂.2 := by simp [hb₂def, sub_eq_add_neg]

    -- non-diagonal after cancelling the translate
    have hne₁ : a₁ ≠ b₁ := by
      intro h
      exact hp₁ne (by
        -- a₁ = b₁ ⇒ a₁ + c = b₁ + c ⇒ p₁.1 = p₁.2
        simpa [ha₁c, hb₁c] using congrArg (fun t : ℤ => t + c) h)
    have hne₂ : a₂ ≠ b₂ := by
      intro h
      exact hp₂ne (by
        -- a₂ = b₂ ⇒ a₂ + c = b₂ + c ⇒ p₂.1 = p.2
        simpa [ha₂c, hb₂c] using congrArg (fun t : ℤ => t + c) h)

    -- membership in the original offDiag
    have hA₁ : (a₁, b₁) ∈ A := by
      simpa [A, Set.offDiag, Set.mem_setOf] using And.intro ha₁B (And.intro hb₁B hne₁)
    have hA₂ : (a₂, b₂) ∈ A := by
      simpa [A, Set.offDiag, Set.mem_setOf] using And.intro ha₂B (And.intro hb₂B hne₂)

    -- rewrite the given equality f p₁ = f p₂ into (a₁ - b₁) = (a₂ - b₂)
    have hfeq' : (a₁ - b₁ : ZMod v) = (a₂ - b₂ : ZMod v) := by
      -- first rewrite both sides to `(ai+ c) - (bi + c)`
      have h' := hfeq
      -- unfold and substitute coordinates
      cases p₁ with
      | mk p1 p2 =>
        cases p₂ with
        | mk q1 q2 =>
          -- turn f pᵢ into differences of (aᵢ+c) and (bᵢ+c)
          have := h'
          -- reduce to equality of those differences
          -- then cancel the translate on each side
          -- left:
          have hL :
            f (a₁ + c, b₁ + c) = (a₁ - b₁ : ZMod v) := by
            dsimp [f];  -- goal: ↑(a₁ + c) - ↑(b₁ + c) = ↑a₁ - ↑b₁
            calc
              (↑(a₁ + c) - ↑(b₁ + c) : ZMod v)
                  = ((↑a₁ + ↑c) - (↑b₁ + ↑c)) := by simp [Int.cast_add]
              _ = (↑a₁ - ↑b₁) := by abel_nf
          -- right:
          have hR :
            f (a₂ + c, b₂ + c) = (a₂ - b₂ : ZMod v) := by
            dsimp [f]
            calc
              (↑(a₂ + c) - ↑(b₂ + c) : ZMod v)
                  = ((↑a₂ + ↑c) - (↑b₂ + ↑c)) := by simp [Int.cast_add]
              _ = (↑a₂ - ↑b₂) := by abel_nf

          -- now use the original equality, rewritten via coordinate identities
          -- f p₁ = f p₂  ⇒  f (a₁+c,b₁+c) = f (a₂+c,b₂+c)
          have h'' : f (a₁ + c, b₁ + c) = f (a₂ + c, b₂ + c) := by
            simp [f, ha₁c, hb₁c, ha₂c, hb₂c] at h' ⊢
            exact h'
          -- cancel the translates using hL, hR
          simpa [hL, hR] using h''

    -- now injectivity back on `A`
    have hf_pre : f (a₁, b₁) = f (a₂, b₂) := by
      dsimp [f]; simpa using hfeq'
    have hpair : (a₁, b₁) = (a₂, b₂) := h_inj hA₁ hA₂ hf_pre
    -- conclude p₁ = p₂ by re-adding `c` componentwise
    apply Prod.ext
    · -- first coordinates
      have hfst : a₁ = a₂ := congrArg Prod.fst hpair
      -- add c and rewrite to p₁.1 = p₂.1
      have hfstc : a₁ + c = a₂ + c := by
        simpa using congrArg (fun t : ℤ => t + c) hfst
      simpa [ha₁c, ha₂c] using hfstc
    · -- second coordinates
      have hsnd : b₁ = b₂ := congrArg Prod.snd hpair
      have hsndc : b₁ + c = b₂ + c := by
        simpa using congrArg (fun t : ℤ => t + c) hsnd
      simpa [hb₁c, hb₂c] using hsndc

  -- 3) Surjective onto `{x | x ≠ 0}`
  · intro y hy
    -- Pull back along the inverse translation using surjectivity of `h`
    rcases h_surj hy with ⟨q, hqA, hqy⟩
    -- Write `q = (a, b)`
    rcases q with ⟨a, b⟩
    have hab :
        a ∈ B ∧ b ∈ B ∧ a ≠ b := by
      simpa [A, Set.offDiag, Set.mem_setOf] using hqA

    -- Build each conjunct explicitly, then package and `simpa`.
    have ha_img : (a + c) ∈ (fun x : ℤ => x + c) '' B :=
      ⟨a, hab.1, by simp⟩
    have hb_img : (b + c) ∈ (fun x : ℤ => x + c) '' B :=
      ⟨b, hab.2.1, by simp⟩
    have hne'   : (a + c) ≠ (b + c) := by
      intro h; exact hab.2.2 (add_right_cancel h)

    have hTriple :
        (a + c) ∈ (fun x : ℤ => x + c) '' B ∧
        (b + c) ∈ (fun x : ℤ => x + c) '' B ∧
        (a + c) ≠ (b + c) :=
      ⟨ha_img, hb_img, hne'⟩

    -- The translated pair lies in `A'`
    -- Now the membership in A' = (image B).offDiag
    have hA' : (a + c, b + c) ∈ A' := by
      simpa [A', Set.offDiag, Set.mem_setOf] using hTriple
    -- And its image under `f` is still `y`
    have hval : f (a + c, b + c) = y := by
      -- cancel translation inside ZMod
      have hcancel : f (a + c, b + c) = f (a, b) := by
        dsimp [f]
        -- goal: ↑(a + c) - ↑(b + c) = ↑a - ↑b
        calc
          (↑(a + c) - ↑(b + c) : ZMod v)
              = ((↑a + ↑c) - (↑b + ↑c)) := by
                  simp [Int.cast_add]
          _   = (↑a - ↑b) := by
                  abel_nf   -- or: simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      -- `hqy : f (a, b) = y` from surjectivity
      simpa [hcancel] using hqy

    exact ⟨(a + c, b + c), hA', hval⟩

/-- If `B` is a PDS modulo `v` and `1,3,9,10,13 ∈ B`, then contradiction. -/
lemma no_pds_of_mem_1_3_9_10_13
    {B : Set ℤ} {v : ℕ} [NeZero v]
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (h1 : (1 : ℤ) ∈ B)
    (h3 : (3 : ℤ) ∈ B)
    (h9 : (9 : ℤ) ∈ B)
    (h10 : (10 : ℤ) ∈ B)
    (h13 : (13 : ℤ) ∈ B) :
    False := by
  -- Translate `B` by `-9`.
  let C : Set ℤ := (fun x : ℤ => x + (-9)) '' B
  -- Translation preserves the PDS property.
  have hPDS_C : IsPerfectDifferenceSetModulo C v :=
    IsPerfectDifferenceSetModulo.translate_right (B := B) (v := v) hPDS (-9)

  -- Show the five shifted members land in `C` as desired:
  have hC_neg8 : (-8 : ℤ) ∈ C := by
    refine ⟨(1 : ℤ), h1, ?_⟩
    simp

  have hC_neg6 : (-6 : ℤ) ∈ C := by
    refine ⟨(3 : ℤ), h3, ?_⟩
    simp

  have hC_0 : (0 : ℤ) ∈ C := by
    refine ⟨(9 : ℤ), h9, ?_⟩
    simp

  have hC_1 : (1 : ℤ) ∈ C := by
    refine ⟨(10 : ℤ), h10, ?_⟩
    simp

  have hC_4 : (4 : ℤ) ∈ C := by
    refine ⟨(13 : ℤ), h13, ?_⟩
    simp

  -- Now apply the `{−8, −6, 0, 1, 4}` autobounds-lemma to `C`.
  exact
    no_pds_of_mem_neg8_neg6_0_1_4_autobounds
      (B := C) (v := v)
      (hPDS := hPDS_C)
      (hneg8 := hC_neg8) (hneg6 := hC_neg6)
      (h0 := hC_0) (h1 := hC_1) (h4 := hC_4)

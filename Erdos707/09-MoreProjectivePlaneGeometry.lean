import Erdos707.«08-FinsetLemmas»

/-- If the order `q` is even (i.e. `q % 2 = 0`), then **every** line carries
at least one absolute point. -/
lemma exists_absPoint_on_line_of_order_even
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] [Fintype L]
    (C : Polarity P L)
    (hq_even : Configuration.ProjectivePlane.order P L % 2 = 0)
    (ℓ : L) :
    (absOnLine C ℓ).Nonempty := by
  classical
  -- From your lemma: the parity of the count is `1`.
  have hmod :
      (absOnLine C ℓ).ncard % 2 = 1 :=
    absOnLine_ncard_mod2_eq_one_of_order_even
      (C := C) (hq_even := hq_even) (ℓ := ℓ)
  -- Show the set cannot be empty (since empty would give `ncard = 0` hence mod 2 = 0).
  have hne : (absOnLine C ℓ) ≠ (∅ : Set P) := by
    intro hempty
    have hzero : (absOnLine C ℓ).ncard = 0 := by
      simp [hempty]
    have : 0 = 1 := by simp [hzero] at hmod
    exact Nat.zero_ne_one this
  exact (Set.nonempty_iff_ne_empty).mpr hne

/-- Existential version of `exists_absPoint_on_line_of_order_even`. -/
lemma exists_mem_absOnLine_of_order_even
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] [Fintype L]
    (C : Polarity P L)
    (hq_even : Configuration.ProjectivePlane.order P L % 2 = 0)
    (ℓ : L) :
    ∃ p : P, p ∈ absOnLine C ℓ := by
  have h := exists_absPoint_on_line_of_order_even (C := C) (hq_even := hq_even) (ℓ := ℓ)
  rcases h with ⟨p, hp⟩
  exact ⟨p, hp⟩

/-- Even-order version: if the order is EVEN and `p` is NOT an absolute point, then there exists
an injective map from the set of lines through `p` to the set of absolute points such that the
image point lies on the originating line. -/
lemma exists_injective_map_linesThrough_to_absPoints_of_order_even
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] [Fintype L]
    (C : Polarity P L)
    (hq_even : Configuration.ProjectivePlane.order P L % 2 = 0)
    {p : P} (hp_notabs : p ∉ polarity_absolutePoints C) :
  ∃ f :
      ({m : L // p ∈ m}) → {x : P // x ∈ polarity_absolutePoints C},
      Function.Injective f
      ∧ ∀ (m : {m : L // p ∈ m}), (f m : P) ∈ (m : L) := by
  classical

  ----------------------------------------------------------------------
  -- Step 1: Every line has at least one absolute point.
  -- Option A (Nonempty version):
  have nonempty_absOn :
      ∀ ℓ : L, (absOnLine C ℓ).Nonempty :=
    fun ℓ => exists_absPoint_on_line_of_order_even (C := C) (hq_even := hq_even) (ℓ := ℓ)

  -- Option B (explicit ∃ version). If you prefer this, comment out Option A and use this:
  -- have exists_absOn :
  --     ∀ ℓ : L, ∃ x : P, x ∈ absOnLine C ℓ :=
  --   fun ℓ => exists_mem_absOnLine_of_order_even (C := C) (hq_even := hq_even) (ℓ := ℓ)
  ----------------------------------------------------------------------

  -- Step 2: For each line through `p`, choose an absolute point on it.
  have hex : ∀ m : {m : L // p ∈ m}, ∃ x : P, x ∈ absOnLine C (m : L) := by
    intro m
    -- If you used Option A:
    rcases nonempty_absOn (m : L) with ⟨x, hx⟩
    exact ⟨x, hx⟩
    -- If you used Option B instead, just:
    -- exact exists_absOn (m : L)

  let g : ({m : L // p ∈ m}) → P := fun m => Classical.choose (hex m)
  have hg : ∀ m : {m : L // p ∈ m}, g m ∈ absOnLine C (m : L) := by
    intro m; exact Classical.choose_spec (hex m)

  -- Package the chosen points as absolute points (first conjunct is "on the line",
  -- second conjunct is "absolute").
  let f : ({m : L // p ∈ m}) → {x : P // x ∈ polarity_absolutePoints C} :=
    fun m =>
      let hx := hg m
      have hx_abs : g m ∈ polarity_absolutePoints C := hx.2
      ⟨g m, hx_abs⟩

  -- Image point lies on its originating line: use the first conjunct now.
  have f_on_line : ∀ m : {m : L // p ∈ m}, (f m : P) ∈ (m : L) := by
    intro m
    have hx := hg m
    simpa using hx.1

  -- Injectivity: points on distinct lines through `p` are distinct.
  have f_inj : Function.Injective f := by
    intro m₁ m₂ h
    -- If carriers differ, chosen points must differ by your lemma; contradiction.
    by_contra h_m_ne
    have h_lines_ne : (m₁ : L) ≠ (m₂ : L) := by
      intro hcar
      apply h_m_ne
      exact Subtype.ext (by simpa using hcar)

    -- Names and basic facts.
    let p₁ : P := (f m₁ : P)
    let p₂ : P := (f m₂ : P)
    have hp₁_abs : p₁ ∈ polarity_absolutePoints C := (f m₁).property
    have hp₂_abs : p₂ ∈ polarity_absolutePoints C := (f m₂).property
    have hp₁_ne_p : p₁ ≠ p := by
      intro h'; exact hp_notabs (h' ▸ hp₁_abs)
    have hp₂_ne_p : p₂ ≠ p := by
      intro h'; exact hp_notabs (h' ▸ hp₂_abs)
    have hp₁m₁ : p₁ ∈ (m₁ : L) := by simpa using f_on_line m₁
    have hp₂m₂ : p₂ ∈ (m₂ : L) := by simpa using f_on_line m₂

    -- Distinct lines through `p` carry distinct non-`p` points.
    have hne : p₁ ≠ p₂ :=
      ne_of_points_on_distinct_lines_through
        (hp_m₁ := m₁.property) (hp₁_m₁ := hp₁m₁) (hp₁_ne_p := hp₁_ne_p)
        (hp_m₂ := m₂.property) (hp₂_m₂ := hp₂m₂)
        (hm₁_ne_m₂ := h_lines_ne)

    -- But `h` says the subtypes are equal, so their values in `P` are equal.
    have : p₁ = p₂ := by simpa [p₁, p₂] using congrArg Subtype.val h
    exact hne this

  exact ⟨f, f_inj, f_on_line⟩

/-- If the order is even and `p` is **not** an absolute point, then there exists a **bijective**
map from the set of lines through `p` to the set of absolute points, and the image point lies
on the originating line. We assume there are exactly `q+1` absolute points and that `q`
is the order. -/
lemma exists_bijective_map_linesThrough_to_absPoints_of_order_even
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Fintype L]
    (C : Polarity P L)
    (q : ℕ)
    (horder : Configuration.ProjectivePlane.order P L = q)
    (hq_even : q % 2 = 0)
    {p : P} (hp_notabs : p ∉ polarity_absolutePoints C)
    (hAbsPts : (polarity_absolutePoints C).ncard = q + 1) :
  ∃ f :
      ({m : L // p ∈ m}) → {x : P // x ∈ polarity_absolutePoints C},
      Function.Bijective f
      ∧ ∀ (m : {m : L // p ∈ m}), (f m : P) ∈ (m : L) := by
  classical
  -- Ensure canonical fintype instance on the subtype `{m : L // p ∈ m}`.
  haveI : DecidablePred (fun m : L => p ∈ m) := Classical.decPred _
  -- 1) obtain an injective selector with the "lies on the line" property (even-order,
  -- p not absolute)
  obtain ⟨f, hf_inj, hf_on⟩ :=
    exists_injective_map_linesThrough_to_absPoints_of_order_even
      (C := C)
      (hq_even := by simpa [horder] using hq_even)
      (p := p) (hp_notabs := hp_notabs)
  -- 2) upgrade injective to bijective using equal cardinalities (`q+1` on both sides)
  have hbij : Function.Bijective f :=
    bijective_linesThrough_to_absPoints
      (C := C) (q := q) (p := p) (horder := horder) (f := f) (hf := hf_inj)
      (hAbsPts := hAbsPts)
  exact ⟨f, hbij, hf_on⟩

/-- From the bijection `linesThrough p ↔ absolute points` (with the on-line property),
build the inverse bijection `absolute points ↔ linesThrough p`, which sends each absolute
point to a line **containing** it. (Even-order version with `p` not absolute.) -/
lemma exists_bijective_map_absPoints_to_linesThrough_of_order_even
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Fintype L]
    (C : Polarity P L)
    (q : ℕ)
    (horder : Configuration.ProjectivePlane.order P L = q)
    (hq_even : q % 2 = 0)
    {p : P} (hp_notabs : p ∉ polarity_absolutePoints C)
    (hAbsPts : (polarity_absolutePoints C).ncard = q + 1)
    [DecidablePred (fun m : L => p ∈ m)] :
  ∃ f :
      ({x : P // x ∈ polarity_absolutePoints C}) → {m : L // p ∈ m},
      Function.Bijective f
      ∧ ∀ (x : {x : P // x ∈ polarity_absolutePoints C}), (x : P) ∈ (f x : L) := by
  classical
  -- Give the absolute-points subtype a `Fintype` instance.
  letI : Fintype ↥(polarity_absolutePoints C) := Fintype.ofFinite _

  -- Obtain the bijection `linesThrough p → absPoints` with the on-line property.
  obtain ⟨f, hf_bij, hf_on⟩ :=
    exists_bijective_map_linesThrough_to_absPoints_of_order_even
      (C := C) (q := q) (horder := horder) (hq_even := hq_even)
      (p := p) (hp_notabs := hp_notabs) (hAbsPts := hAbsPts)

  -- Package `f` as an equivalence and take its inverse.
  let e : ({m : L // p ∈ m}) ≃ {x : P // x ∈ polarity_absolutePoints C} :=
    Equiv.ofBijective f hf_bij
  let g : ({x : P // x ∈ polarity_absolutePoints C}) → {m : L // p ∈ m} := e.symm

  -- Return the inverse map, its bijectivity, and the "point lies on its image line" property.
  refine ⟨g, e.symm.bijective, ?_⟩
  intro x
  -- From `e.right_inv x : e (g x) = x`, pass to underlying `P`-points.
  have hx₀ : e (g x) = x := e.right_inv x
  have hx' : (f (g x) : P) = (x : P) := by
    change (e (g x) : P) = (x : P)
    exact congrArg Subtype.val hx₀
  -- Use the on-line property for `f (g x)` and rewrite.
  simpa [hx'] using hf_on (g x)

/-- Even-order, three-point formulation with global cardinalities:
If `p₁` and `p₂` are distinct absolute points on the same line `ℓ` and `p` is a third point on `ℓ`
distinct from both `p₁` and `p₂`, then `p` is also absolute.

We assume the plane has order `q` and there are exactly `q+1` absolute points. -/
lemma abs_of_third_point_on_line_with_two_absPoints_of_order_even
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] [Fintype L]
    (C : Polarity P L)
    (q : ℕ)
    (horder : Configuration.ProjectivePlane.order P L = q)
    (hq_even : q % 2 = 0)
    (hAbsPts : (polarity_absolutePoints C).ncard = q + 1)
    {ℓ : L} {p p₁ p₂ : P}
    (hp₁_abs : p₁ ∈ polarity_absolutePoints C)
    (hp₂_abs : p₂ ∈ polarity_absolutePoints C)
    (hp₁ℓ : p₁ ∈ ℓ) (hp₂ℓ : p₂ ∈ ℓ)
    (hp₁_ne_hp₂ : p₁ ≠ p₂)
    (hpℓ : p ∈ ℓ) (hp_ne₁ : p ≠ p₁) (hp_ne₂ : p ≠ p₂)
    [DecidablePred (fun m : L => p ∈ m)] :
    p ∈ polarity_absolutePoints C := by
  classical
  -- Give the absolute-points subtype a `Fintype` instance.
  letI : Fintype ↥(polarity_absolutePoints C) := Fintype.ofFinite _

  -- Suppose `p` is not absolute; we derive a contradiction.
  by_contra hp_notabs
  have hp_notabs' : p ∉ polarity_absolutePoints C := hp_notabs

  -- Even-order inverse bijection: absolute points ↔ lines through `p`,
  -- with the property that each absolute point lies on its image line.
  obtain ⟨g, hg_bij, hg_on⟩ :=
    exists_bijective_map_absPoints_to_linesThrough_of_order_even
      (C := C) (q := q) (horder := horder) (hq_even := hq_even)
      (p := p) (hp_notabs := hp_notabs') (hAbsPts := hAbsPts)

  -- Package `p₁, p₂` as absolute-point subtypes.
  set x₁ : {x : P // x ∈ polarity_absolutePoints C} := ⟨p₁, hp₁_abs⟩
  set x₂ : {x : P // x ∈ polarity_absolutePoints C} := ⟨p₂, hp₂_abs⟩

  -- Show `g x₁ = ⟨ℓ, hpℓ⟩` using your "distinct lines through p" lemma (for uniqueness).
  have gx₁_eq : g x₁ = ⟨ℓ, hpℓ⟩ := by
    -- Both lines `g x₁` and `ℓ` pass through `p`, and both contain `p₁`.
    -- If they were distinct, we'd get `p₁ ≠ p₁`, contradiction.
    have hp_mem_gx₁ : p ∈ (g x₁ : L) := (g x₁).property
    have hp₁_mem_gx₁ : p₁ ∈ (g x₁ : L) := by simpa using hg_on x₁
    have : (g x₁ : L) = ℓ := by
      by_contra hneq
      have hneq' : (g x₁ : L) ≠ ℓ := hneq
      have contra :=
        ne_of_points_on_distinct_lines_through
          (hp_m₁ := hp_mem_gx₁) (hp₁_m₁ := hp₁_mem_gx₁) (hp₁_ne_p := by exact hp_ne₁.symm)
          (hp_m₂ := hpℓ) (hp₂_m₂ := hp₁ℓ) (hm₁_ne_m₂ := hneq')
      exact (contra rfl).elim
    -- upgrade to equality of subtypes
    exact Subtype.ext (by simpa using this)

  -- Similarly, `g x₂ = ⟨ℓ, hpℓ⟩`.
  have gx₂_eq : g x₂ = ⟨ℓ, hpℓ⟩ := by
    have hp_mem_gx₂ : p ∈ (g x₂ : L) := (g x₂).property
    have hp₂_mem_gx₂ : p₂ ∈ (g x₂ : L) := by simpa using hg_on x₂
    have : (g x₂ : L) = ℓ := by
      by_contra hneq
      have hneq' : (g x₂ : L) ≠ ℓ := hneq
      have contra :=
        ne_of_points_on_distinct_lines_through
          (hp_m₁ := hp_mem_gx₂) (hp₁_m₁ := hp₂_mem_gx₂) (hp₁_ne_p := by exact hp_ne₂.symm)
          (hp_m₂ := hpℓ) (hp₂_m₂ := hp₂ℓ) (hm₁_ne_m₂ := hneq')
      exact (contra rfl).elim
    exact Subtype.ext (by simpa using this)

  -- Injectivity of `g` now forces `x₁ = x₂`, contradicting `p₁ ≠ p₂`.
  have : x₁ = x₂ := by
    -- `g` is injective since it's bijective.
    have hinj : Function.Injective g := hg_bij.injective
    exact hinj (gx₁_eq.trans gx₂_eq.symm)
  have : p₁ = p₂ := by
    -- equal subtypes ⇒ equal underlying points
    simpa using congrArg Subtype.val this

  exact hp₁_ne_hp₂ this

/-- Even-order version with global cardinalities:
If a line `ℓ` contains two distinct absolute points, then **every** point of `ℓ` is absolute.
We assume the plane has order `q` and there are exactly `q+1` absolute points. -/
lemma all_points_on_line_abs_of_two_absPoints_of_order_even
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] [Fintype L]
    (C : Polarity P L)
    (q : ℕ)
    (horder : Configuration.ProjectivePlane.order P L = q)
    (hq_even : q % 2 = 0)
    (hAbsPts : (polarity_absolutePoints C).ncard = q + 1)
    {ℓ : L} {p₁ p₂ : P}
    (hp₁_abs : p₁ ∈ polarity_absolutePoints C)
    (hp₂_abs : p₂ ∈ polarity_absolutePoints C)
    (hp₁ℓ : p₁ ∈ ℓ) (hp₂ℓ : p₂ ∈ ℓ)
    (hp₁_ne_hp₂ : p₁ ≠ p₂) :
    ∀ p : P, p ∈ ℓ → p ∈ polarity_absolutePoints C := by
  classical
  intro p hpℓ
  -- If `p` is one of the given absolute points, we are done.
  by_cases h1 : p = p₁
  · simpa [h1] using hp₁_abs
  by_cases h2 : p = p₂
  · simpa [h2] using hp₂_abs
  -- Otherwise, apply the 3-point lemma to `p, p₁, p₂` on the same line `ℓ`.
  -- Provide a local decidable instance for `{m : L // p ∈ m}`.
  letI : DecidablePred (fun m : L => p ∈ m) := Classical.decPred _
  exact
    abs_of_third_point_on_line_with_two_absPoints_of_order_even
      (C := C) (q := q) (horder := horder) (hq_even := hq_even) (hAbsPts := hAbsPts)
      (ℓ := ℓ) (p := p) (p₁ := p₁) (p₂ := p₂)
      (hp₁_abs := hp₁_abs) (hp₂_abs := hp₂_abs)
      (hp₁ℓ := hp₁ℓ) (hp₂ℓ := hp₂ℓ) (hp₁_ne_hp₂ := hp₁_ne_hp₂)
      (hpℓ := hpℓ) (hp_ne₁ := h1) (hp_ne₂ := h2)

/-- **Converse.** If `x` is an absolute point for the negation polarity in the PDS geometry,
then the double of `x` (as a residue mod `v`) is represented by some `b ∈ B`. -/
lemma exists_coe_eq_double_of_mem_polarity_absolutePoints_pdsNegPolarity
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hv3 : 3 ≤ v)
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite) (hcard : B.ncard = q + 1) (hq3 : 3 ≤ q + 1)
    (x : ZMod v)
    (hx_abs :
      x ∈
        @polarity_absolutePoints (ZMod v) (ZMod v)
          (pdsMembershipFlipped B v)
          (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
          (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)) :
    ∃ b ∈ B, (b : ZMod v) = x + x := by
  -- Unfold “absolute” for the negation polarity: `x ∈ φ x` with `φ x = -x`,
  -- i.e. `x ∈ pdsLine B v (-x)`.
  have hx_on_neg :
      x ∈ pdsLine B v (-x) := by
    simpa [polarity_absolutePoints, pdsNegPolarity] using hx_abs
  -- Now use your characterization of membership on the `-x` line.
  exact (mem_negLine_iff_exists_coe_eq_double B v x).1 hx_on_neg

/-- From PDS + `#B = q+1` + `1,2,4,8 ∈ B` and `v ≥ 3`, we get:
- `1,2,4` are absolute and lie on `pdsLine B v 0`,
- and `q % 2 = 0`. -/
lemma abs_collinear_and_q_mod2_zero_of_mem_1_2_4_8
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hv3 : 3 ≤ v)
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite)
    (hcard : B.ncard = q + 1)
    (hq3 : 3 ≤ q + 1)
    (h1 : 1 ∈ B) (h2 : 2 ∈ B) (h4 : 4 ∈ B) (h8 : 8 ∈ B) :
    ((1 : ZMod v) ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
        (pdsMembershipFlipped B v)
        (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
        (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3))
    ∧
    ((2 : ZMod v) ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
        (pdsMembershipFlipped B v)
        (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
        (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3))
    ∧
    ((4 : ZMod v) ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
        (pdsMembershipFlipped B v)
        (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
        (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3))
    ∧
    ((1 : ZMod v) ∈ pdsLine B v 0
     ∧ (2 : ZMod v) ∈ pdsLine B v 0
     ∧ (4 : ZMod v) ∈ pdsLine B v 0)
    ∧
    q % 2 = 0 := by
  -- put instances in scope if needed
  letI : Membership (ZMod v) (ZMod v) := pdsMembershipFlipped B v
  letI : Configuration.ProjectivePlane (ZMod v) (ZMod v) :=
    pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3

  -- absoluteness + collinearity
  obtain ⟨h1abs, h2abs, h4abs, h1on0, h2on0, h4on0⟩ :=
    abs_1_2_4_and_collinear_of_mem_1_2_4_8
      (hv3 := hv3) (hPDS := hPDS) (hfin := hfin) (hcard := hcard) (hq3 := hq3)
      (h1 := h1) (h2 := h2) (h4 := h4) (h8 := h8)

  -- evenness
  have hqEven : Even q :=
    q_even_of_pds_mem_1_2_4_8 (hPDS := hPDS) (hfin := hfin) (hcard := hcard)
      (h1 := h1) (h2 := h2) (h4 := h4) (h8 := h8)
  have hq_mod2_zero : q % 2 = 0 := by
    rcases hqEven with ⟨k, hk⟩
    -- turn `q = k + k` into `q = 2 * k`
    have : 2 ∣ q := ⟨k, by simpa [two_mul] using hk⟩
    exact Nat.mod_eq_zero_of_dvd this

  exact ⟨h1abs, h2abs, h4abs, ⟨h1on0, h2on0, h4on0⟩, hq_mod2_zero⟩

/-- If a finite set `B : Set ℕ` has size `q + 1` and contains `1, 2, 4, 8, 13`,
then `q ≥ 4`. -/
lemma q_ge_four_of_mem_1_2_4_8_13
    {B : Set ℤ} {q : ℕ}
    (hfin : B.Finite)
    (hcard : B.ncard = q + 1)
    (h1 : 1 ∈ B) (h2 : 2 ∈ B) (h4 : 4 ∈ B) (h8 : 8 ∈ B) (h13 : 13 ∈ B) :
    4 ≤ q := by
  classical
  -- package the five required elements into a finset
  let T : Finset ℤ := {1, 2, 4, 8, 13}
  have hT_card : T.card = 5 := by simp [T]

  -- `T ⊆ hfin.toFinset`
  have hT_subset : T ⊆ hfin.toFinset := by
    intro x hx
    have hx_cases : x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 ∨ x = 13 := by
      simpa [T, Finset.mem_insert, Finset.mem_singleton] using hx
    have hxB : x ∈ B := by
      rcases hx_cases with rfl | rfl | rfl | rfl | rfl
      · simpa using h1
      · simpa using h2
      · simpa using h4
      · simpa using h8
      · simpa using h13
    simpa [Set.mem_toFinset] using hxB

  -- From the subset, deduce `5 ≤ (hfin.toFinset).card`
  have h5le_toFin : 5 ≤ (hfin.toFinset).card := by
    have := Finset.card_mono hT_subset
    simpa [hT_card] using this

  -- Bridge `ncard` and `toFinset.card`
  have hBcard : B.ncard = hfin.toFinset.card :=
    Set.ncard_eq_toFinset_card (α := ℤ) (s := B) (hs := hfin)

  -- Hence `5 ≤ B.ncard`
  have h5le_ncard : 5 ≤ B.ncard := by
    simpa [hBcard] using h5le_toFin

  -- And thus `5 ≤ q + 1`, i.e. `4 ≤ q`
  have h5le : 5 ≤ q + 1 := by simpa [hcard] using h5le_ncard
  exact (Nat.succ_le_succ_iff.mp (by simpa [Nat.succ_eq_add_one] using h5le))

/-- If `B` is a PDS mod `v`, `#B = q+1`, and `1,2,4,8 ∈ B`, then `8` is absolute. -/
lemma eight_abs_of_pds_mem_1_2_4_8
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hv3 : 3 ≤ v)
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite)
    (hcard : B.ncard = q + 1)
    (hq3 : 3 ≤ q + 1)
    -- we assume we have this for the PDS geometry; if you have a named lemma, use it here
    (hAbsPts :
      (@polarity_absolutePoints (ZMod v) (ZMod v)
        (pdsMembershipFlipped B v)
        (pdsProjectivePlane (B := B) (v := v) (q := q)
          hv3 hPDS hfin hcard hq3)
        (pdsNegPolarity (B := B) (v := v) (q := q)
          hv3 hPDS hfin hcard hq3)).ncard = q + 1)
    (h1 : 1 ∈ B) (h2 : 2 ∈ B) (h4 : 4 ∈ B) (h8 : 8 ∈ B) :
    ((8 : ZMod v) ∈
      @polarity_absolutePoints (ZMod v) (ZMod v)
        (pdsMembershipFlipped B v)
        (pdsProjectivePlane (B := B) (v := v) (q := q)
          hv3 hPDS hfin hcard hq3)
        (pdsNegPolarity (B := B) (v := v) (q := q)
          hv3 hPDS hfin hcard hq3)) := by
  classical
  -- Freeze the instances behind names and use them consistently
  let PP :=
    pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3
  letI : Membership (ZMod v) (ZMod v) := pdsMembershipFlipped B v
  letI : Configuration.ProjectivePlane (ZMod v) (ZMod v) := PP
  let C :=
    pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3
  -- Use your packed lemma: 1,2,4 absolute; 1,2,4 on the zero-translate line; and q % 2 = 0.
  have hpack :=
    abs_collinear_and_q_mod2_zero_of_mem_1_2_4_8
      (B := B) (v := v) (q := q)
      hv3 hPDS hfin hcard hq3 h1 h2 h4 h8
  rcases hpack with ⟨h1abs, h2abs, _h4abs, h_on_line, hq_even⟩
  rcases h_on_line with ⟨h1_on_set, h2_on_set, _h4_on_set⟩

  -- Work with the line parameter 0 : ZMod v (not the set)
  let ℓ : ZMod v := 0
  -- Convert set-membership `p ∈ pdsLine B v 0` into line-membership `p ∈ ℓ`
  have h1ℓ : (1 : ZMod v) ∈ ℓ := by simpa [ℓ, pdsMembershipFlipped] using h1_on_set
  have h2ℓ : (2 : ZMod v) ∈ ℓ := by simpa [ℓ, pdsMembershipFlipped] using h2_on_set

  -- Put 8 on that line using your translate lemma at t=0, then convert
  have h8_on_set : (8 : ZMod v) ∈ pdsLine B v 0 :=
    (mem_pdsLine_iff_sub_coe_mem B v (8 : ZMod v) (0 : ZMod v)).2 ⟨8, h8, by simp⟩
  have h8ℓ : (8 : ZMod v) ∈ ℓ := by simpa [ℓ, pdsMembershipFlipped, sub_zero] using h8_on_set

  -- The plane has order q
  have horder :
      @Configuration.ProjectivePlane.order (ZMod v) (ZMod v)
        (pdsMembershipFlipped B v)
        (pdsProjectivePlane (B := B) (v := v) (q := q)
          hv3 hPDS hfin hcard hq3)
      = q :=
    pdsProjectivePlane_order_eq
      (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3

  -- helper: 1 ≠ 2 in ZMod v (since v ≥ 3)
  have h12 : (1 : ZMod v) ≠ 2 := by
    simpa using (one_ne_two_zmod_of_three_le (v := v) hv3)

  -- Build the "all points on ℓ are absolute" function,
  -- then apply it to `8` with the membership proof `h8ℓ`.
  have all_on_line :
      ∀ p : ZMod v, p ∈ ℓ →
        p ∈ polarity_absolutePoints C :=
    all_points_on_line_abs_of_two_absPoints_of_order_even
      (C := C) (q := q) (horder := horder)
      (hq_even := by simpa using hq_even)
      (hAbsPts := hAbsPts)
      (ℓ := ℓ) (p₁ := (1 : ZMod v)) (p₂ := (2 : ZMod v))
      (hp₁_abs := h1abs) (hp₂_abs := h2abs)
      (hp₁ℓ := h1ℓ) (hp₂ℓ := h2ℓ)
      (hp₁_ne_hp₂ := h12)

  exact all_on_line (8 : ZMod v) h8ℓ

/-- Under the PDS hypotheses and `1,2,4,8 ∈ B`, the residue `16 (mod v)` is
represented by an element of `B`. -/
lemma residue16_in_B_of_pds_mem_1_2_4_8
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hv3 : 3 ≤ v)
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite)
    (hcard : B.ncard = q + 1)
    (hq3 : 3 ≤ q + 1)
    (h1 : 1 ∈ B) (h2 : 2 ∈ B) (h4 : 4 ∈ B) (h8 : 8 ∈ B) :
    ∃ b ∈ B, (b : ZMod v) = (16 : ZMod v) := by
  classical
  -- Fix instances/structures to avoid definally-unequal instance issues
  let PP :=
    pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3
  letI : Membership (ZMod v) (ZMod v) := pdsMembershipFlipped B v
  letI : Configuration.ProjectivePlane (ZMod v) (ZMod v) := PP
  let C :=
    pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3

  -- `v` is odd from the PDS size/finition hypotheses
  have hodd : v % 2 = 1 :=
    IsPerfectDifferenceSetModulo.mod_two_eq_one
      (B := B) (v := v) (q := q) hPDS hfin hcard

  -- Cardinality of absolute points = q+1 (for negation polarity in this geometry)
  have hAbsPts :
      (@polarity_absolutePoints (ZMod v) (ZMod v)
        (pdsMembershipFlipped B v) PP C).ncard = q + 1 := by
    simpa [PP, C] using
      ncard_absolutePoints_pdsNegPolarity
        (B := B) (v := v) (q := q)
        hv3 hodd hPDS hfin hcard hq3

  -- 8 is absolute by your previous result
  have h8_abs :
      (8 : ZMod v) ∈
        @polarity_absolutePoints (ZMod v) (ZMod v)
          (pdsMembershipFlipped B v) PP C :=
    eight_abs_of_pds_mem_1_2_4_8
      (B := B) (v := v) (q := q)
      hv3 hPDS hfin hcard hq3 hAbsPts h1 h2 h4 h8

  -- Absolute ↔ “double is represented”: specialize at x = 8
  have hiff :=
    (mem_polarity_absolutePoints_pdsNegPolarity_iff_exists_coe_eq_double
      (B := B) (v := v) (q := q)
      hv3 hPDS hfin hcard hq3 (x := (8 : ZMod v)))

  -- Extract the witness and finish
  obtain ⟨b, hbB, hb⟩ := hiff.mp h8_abs
  refine ⟨b, hbB, ?_⟩
  -- Turn `(8 : ZMod v) + 8` into a cast of a Nat sum
  have h_add_cast :
      (8 : ZMod v) + (8 : ZMod v) = ((8 + 8 : ℕ) : ZMod v) := by
    -- `((8+8 : ℕ) : ZMod v) = (8 : ZMod v) + (8 : ZMod v)` is `Nat.cast_add`;
    -- we just use its symmetry.
    simpa [Nat.cast_add] using (Nat.cast_add (R := ZMod v) 8 8).symm
  -- Fold `8 + 8` to `16` in ℕ, then cast
  have h_fold : ((8 + 8 : ℕ) : ZMod v) = (16 : ZMod v) := by
    have h88n : (8 + 8 : ℕ) = 16 := by decide
    simp [h88n]
  -- Chain the equalities
  exact hb.trans (h_add_cast.trans h_fold)

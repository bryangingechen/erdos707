import Erdos707.«06-AbsoluteLineParity»

/-- If `f : α → β` is injective between finite types of the same cardinality,
then `f` is bijective. -/
lemma bijective_of_injective_card_eq
  {α β : Type*} [Fintype α] [Fintype β]
  (f : α → β) (hf : Function.Injective f)
  (h : Fintype.card α = Fintype.card β) :
  Function.Bijective f := by
  classical
  refine ⟨hf, ?_⟩
  -- From `card α = card β` we get an equivalence `α ≃ β`.
  obtain ⟨e⟩ := Fintype.card_eq.mp h  -- `e : α ≃ β`
  -- Make an injective endomap on `β`.
  let g : β → β := fun y => f (e.symm y)
  have hg_inj : Function.Injective g := hf.comp e.symm.injective
  -- On a finite type, injective endomap is surjective.
  have hg_surj : Function.Surjective g :=
    (Finite.injective_iff_surjective (f := g)).1 hg_inj
  -- Unpack surjectivity of `g` to get surjectivity of `f`.
  intro y
  rcases hg_surj y with ⟨y₀, hy₀⟩
  exact ⟨e.symm y₀, hy₀⟩

/-- If `Nat.card` of a type equals `x`, then `Fintype.card` also equals `x`. -/
lemma fintype_card_eq_of_nat_card_eq
  {α : Type*} [Fintype α] {x : ℕ}
  (h : Nat.card α = x) : Fintype.card α = x := by
  exact (Fintype.card_eq_nat_card (α := α)).trans h

/-- In a projective plane, the number of lines through `p` is `order + 1` (as a `Nat.card`). -/
lemma nat_card_linesThrough_eq_order_add_one
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Fintype L]
    (p : P) :
  Nat.card {m : L // p ∈ m} = Configuration.ProjectivePlane.order P L + 1 := by
  -- `lineCount L p` *is* this `Nat.card`, and `lineCount_eq` says it's `order+1`.
  simpa [Configuration.lineCount, Configuration.ProjectivePlane.order]
    using Configuration.ProjectivePlane.lineCount_eq (P := P) (L := L) (p := p)

/-- If `order = q`, then there are `q+1` lines through `p` (as a `Fintype.card`). -/
lemma card_linesThrough_eq_q_add_one
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Fintype L]
    (p : P) (q : ℕ)
    [DecidablePred (fun m : L => p ∈ m)]
    (horder : Configuration.ProjectivePlane.order P L = q) :
  Fintype.card {m : L // p ∈ m} = q + 1 := by
  -- First get the `Nat.card` statement, then switch to `Fintype.card` and rewrite `order`.
  have h₁ : Nat.card {m : L // p ∈ m} = Configuration.ProjectivePlane.order P L + 1 :=
    nat_card_linesThrough_eq_order_add_one (P := P) (L := L) p
  have h₂ : Fintype.card {m : L // p ∈ m} = Configuration.ProjectivePlane.order P L + 1 :=
    fintype_card_eq_of_nat_card_eq (α := {m : L // p ∈ m}) h₁
  simpa [horder] using h₂

/-- If a set `s` has `s.ncard = x`, then the subtype `s` has `Fintype.card = x`. -/
lemma Set.fintype_card_of_ncard_eq
  {α : Type*} (s : Set α) [Fintype s] {x : ℕ}
  (h : s.ncard = x) : Fintype.card s = x := by
  have h1 : Fintype.card s = Nat.card s :=
    Fintype.card_eq_nat_card (α := s)
  have h2 : Nat.card s = s.ncard :=
    _root_.Nat.card_coe_set_eq (s := s)
  exact (h1.trans h2).trans h

/-- If the plane has order `q`, there are `q+1` absolute points, and
`f` is an injective map from the lines through `p` to the absolute points,
then `f` is bijective. -/
lemma bijective_linesThrough_to_absPoints
  {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Fintype L]
  (C : Polarity P L) (q : ℕ) {p : P}
  [DecidablePred (fun m : L => p ∈ m)]
  (horder : Configuration.ProjectivePlane.order P L = q)
  (f : ({m : L // p ∈ m}) → {x : P // x ∈ polarity_absolutePoints C})
  (hf : Function.Injective f)
  (hAbsPts : (polarity_absolutePoints C).ncard = q + 1) :
  Function.Bijective f := by
  classical
  -- Give `Fintype` instance for absolute points (no decidability required).
  letI : Fintype ↥(polarity_absolutePoints C) := Fintype.ofFinite _
  -- |lines through p| = q + 1
  have hLines :
      Fintype.card {m : L // p ∈ m} = q + 1 :=
    card_linesThrough_eq_q_add_one (p := p) (q := q) (horder := horder)
  -- |absolute points| = q + 1  (from `ncard` → `Fintype.card`)
  have hAbsCard :
      Fintype.card ↥(polarity_absolutePoints C) = q + 1 :=
    Set.fintype_card_of_ncard_eq (s := polarity_absolutePoints C) hAbsPts
  -- Equal cardinalities
  have hcard :
      Fintype.card {m : L // p ∈ m}
        = Fintype.card ↥(polarity_absolutePoints C) :=
    hLines.trans hAbsCard.symm
  -- Injective + equal finite cardinals ⇒ bijective
  exact bijective_of_injective_card_eq f hf hcard

/-- If the order is odd and `p` is an absolute point, then there exists a **bijective** map
from the set of lines through `p` to the set of absolute points, and the image point lies
on the originating line. We assume there are exactly `q+1` absolute points and that
`q` is the order. -/
lemma exists_bijective_map_linesThrough_to_absPoints_of_order_odd
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Fintype L]
    (C : Polarity P L)
    (q : ℕ)
    (horder : Configuration.ProjectivePlane.order P L = q)
    (hq_odd : q % 2 = 1)
    {p : P} (hp : p ∈ polarity_absolutePoints C)
    (hAbsPts : (polarity_absolutePoints C).ncard = q + 1) :
  ∃ f :
      ({m : L // p ∈ m}) → {x : P // x ∈ polarity_absolutePoints C},
      Function.Bijective f
      ∧ ∀ (m : {m : L // p ∈ m}), (f m : P) ∈ (m : L) := by
  classical
  -- decidability so `{m : L // p ∈ m}` has the canonical `Subtype.fintype`
  haveI : DecidablePred (fun m : L => p ∈ m) := Classical.decPred _
  -- 1) get an injective map with the on-line property
  obtain ⟨f, hf_inj, hf_on⟩ :=
    exists_injective_map_linesThrough_to_absPoints_of_order_odd
      C (by simpa [horder] using hq_odd) hp
  -- 2) upgrade to bijection using equal cardinalities
  have hbij :
      Function.Bijective f :=
    bijective_linesThrough_to_absPoints
      C q (p := p) (horder := horder) (f := f) (hf := hf_inj)
      (hAbsPts := hAbsPts)
  exact ⟨f, hbij, hf_on⟩

/-- From the bijection `linesThrough p ↔ absolute points` (with the on-line property),
build the inverse bijection `absolute points ↔ linesThrough p`, which sends each absolute
point to a line **containing** it. -/
lemma exists_bijective_map_absPoints_to_linesThrough_of_order_odd
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Fintype L]
    (C : Polarity P L)
    (q : ℕ)
    (horder : Configuration.ProjectivePlane.order P L = q)
    (hq_odd : q % 2 = 1)
    {p : P} (hp : p ∈ polarity_absolutePoints C)
    (hAbsPts : (polarity_absolutePoints C).ncard = q + 1)
    [DecidablePred (fun m : L => p ∈ m)] :
  ∃ f :
      ({x : P // x ∈ polarity_absolutePoints C}) → {m : L // p ∈ m},
      Function.Bijective f
      ∧ ∀ (x : {x : P // x ∈ polarity_absolutePoints C}), (x : P) ∈ (f x : L) := by
  letI : Fintype ↥(polarity_absolutePoints C) := Fintype.ofFinite _

  obtain ⟨f, hf_bij, hf_on⟩ :=
    exists_bijective_map_linesThrough_to_absPoints_of_order_odd
      (C := C) (q := q) (horder := horder) (hq_odd := hq_odd) (hp := hp)
      (hAbsPts := hAbsPts)

  -- Package `f` as an equivalence and take its inverse.
  let e : ({m : L // p ∈ m}) ≃ {x : P // x ∈ polarity_absolutePoints C} :=
    Equiv.ofBijective f hf_bij
  let g : ({x : P // x ∈ polarity_absolutePoints C}) → {m : L // p ∈ m} := e.symm

  -- e : linesThrough p ≃ absPoints,  g := e.symm
  refine ⟨g, e.symm.bijective, ?_⟩
  intro x
  -- `e.right_inv x : e (g x) = x`
  have hx₀ : e (g x) = x := e.right_inv x
  -- move to underlying points in `P`
  have hx' : (f (g x) : P) = (x : P) := by
    change (e (g x) : P) = (x : P)
    exact congrArg Subtype.val hx₀
  -- rewrite the membership statement
  simpa [hx'] using hf_on (g x)

/-- If `f` sends each absolute point `x` to a line through `p` that contains `x`,
then for any absolute point `q`, the line `f ⟨q, _⟩` contains both `p` and `q`. -/
lemma image_line_contains_p_and_q'
  {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
  (C : Polarity P L) (p q : P)
  (f : ({x : P // x ∈ polarity_absolutePoints C}) → {m : L // p ∈ m})
  (hf_on : ∀ x, (x : P) ∈ (f x : L))
  (hq_abs : q ∈ polarity_absolutePoints C) :
  p ∈ (f ⟨q, hq_abs⟩ : L) ∧ q ∈ (f ⟨q, hq_abs⟩ : L) := by
  -- `p` lies on the image line by the subtype property of `f ⟨q, hq_abs⟩`.
  have hp_on : p ∈ (f ⟨q, hq_abs⟩ : L) := (f ⟨q, hq_abs⟩).property
  -- `q` lies on the image line by the on-line hypothesis `hf_on`.
  have hq_on : q ∈ (f ⟨q, hq_abs⟩ : L) := by
    simpa using (hf_on ⟨q, hq_abs⟩)
  exact ⟨hp_on, hq_on⟩

/-- **Uniqueness of the other absolute point on a line through an absolute point**.
If the projective plane has odd order `q`, there are exactly `q+1` absolute points,
and `p` is an absolute point, then on any line `ℓ` through `p` there is at most one
other absolute point. In particular, if `p₁` and `p₂` are absolute points on `ℓ`
with `p₁ ≠ p` and `p₂ ≠ p`, then `p₁ = p₂`. -/
lemma unique_other_absPoint_on_line_through_absPoint_of_order_odd
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Fintype L]
    (C : Polarity P L)
    (q : ℕ)
    (horder : Configuration.ProjectivePlane.order P L = q)
    (hq_odd : q % 2 = 1)
    {p : P} (hp : p ∈ polarity_absolutePoints C)
    (hAbsPts : (polarity_absolutePoints C).ncard = q + 1)
    (ℓ : L) (hpℓ : p ∈ ℓ)
    {p₁ p₂ : P}
    (hp₁_abs : p₁ ∈ polarity_absolutePoints C) (hp₁ℓ : p₁ ∈ ℓ) (hp₁_ne : p₁ ≠ p)
    (hp₂_abs : p₂ ∈ polarity_absolutePoints C) (hp₂ℓ : p₂ ∈ ℓ) (hp₂_ne : p₂ ≠ p) :
  p₁ = p₂ := by
  classical
  -- We will use the bijection `abs points ↔ lines through p` with the on-line property.
  haveI : DecidablePred (fun m : L => p ∈ m) := Classical.decPred _
  obtain ⟨g, hbij, h_on⟩ :=
    exists_bijective_map_absPoints_to_linesThrough_of_order_odd
      (C := C) (q := q) (horder := horder) (hq_odd := hq_odd)
      (hp := hp) (hAbsPts := hAbsPts)

  -- Package the absolute points `p₁, p₂` as subtypes.
  let x₁ : {x : P // x ∈ polarity_absolutePoints C} := ⟨p₁, hp₁_abs⟩
  let x₂ : {x : P // x ∈ polarity_absolutePoints C} := ⟨p₂, hp₂_abs⟩

  -- Show that `g x₁` is exactly the line `ℓ` (equality in the subtype comes from equality of vals).
  have g_x₁_eq : (g x₁ : L) = ℓ := by
    -- `p ∈ g x₁` from subtype property; `p₁ ∈ g x₁` from the on-line property.
    have hp_on : p ∈ (g x₁ : L) := (g x₁).property
    have hp₁_on : p₁ ∈ (g x₁ : L) := by simpa using h_on x₁
    -- Uniqueness of the line through the two distinct points `p` and `p₁`.
    -- Either `p₁ = p` (ruled out) or the two lines coincide.
    have h :=
      (Configuration.Nondegenerate.eq_or_eq
        (P := P) (L := L)
        (p₁ := p) (p₂ := p₁)
        (l₁ := (g x₁ : L)) (l₂ := ℓ)
        (hp_on) (by simpa using hp₁_on)
        (hpℓ)   (hp₁ℓ))
    rcases h with h_eq | h_lines
    · exact (hp₁_ne h_eq.symm).elim
    · exact h_lines

  -- Similarly for `g x₂`.
  have g_x₂_eq : (g x₂ : L) = ℓ := by
    have hp_on : p ∈ (g x₂ : L) := (g x₂).property
    have hp₂_on : p₂ ∈ (g x₂ : L) := by simpa using h_on x₂
    have h :=
      (Configuration.Nondegenerate.eq_or_eq
        (P := P) (L := L)
        (p₁ := p) (p₂ := p₂)
        (l₁ := (g x₂ : L)) (l₂ := ℓ)
        (hp_on) (by simpa using hp₂_on)
        (hpℓ)   (hp₂ℓ))
    rcases h with h_eq | h_lines
    · exact (hp₂_ne h_eq.symm).elim
    · exact h_lines

  -- From `(g x₁ : L) = ℓ = (g x₂ : L)`, we get equality in the subtype:
  have g_x₁_eq_g_x₂ : g x₁ = g x₂ := by
    apply Subtype.ext
    simp [g_x₁_eq, g_x₂_eq]

  -- Injectivity of `g` forces `x₁ = x₂`, hence `p₁ = p₂`.
  have inj := hbij.1
  have : x₁ = x₂ := inj g_x₁_eq_g_x₂
  simpa [x₁, x₂] using congrArg Subtype.val this

/-- If `q` is odd and there are exactly `q+1` absolute points, then no line contains
three *distinct* absolute points. Equivalently, among any three absolute points on a line,
two must be equal. -/
lemma no_three_distinct_absPoints_on_a_line_of_order_odd
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Fintype L]
    (C : Polarity P L) (q : ℕ)
    (horder : Configuration.ProjectivePlane.order P L = q)
    (hq_odd : q % 2 = 1)
    (hAbsPts : (polarity_absolutePoints C).ncard = q + 1) :
  ∀ ℓ : L, ∀ {a b c : P},
    a ∈ polarity_absolutePoints C → b ∈ polarity_absolutePoints C →
    c ∈ polarity_absolutePoints C → a ∈ ℓ → b ∈ ℓ → c ∈ ℓ →
    a = b ∨ a = c ∨ b = c := by
  classical
  intro ℓ a b c ha hb hc haℓ hbℓ hcℓ
  -- If `a=b` or `a=c`, done.
  by_cases h_ab : a = b
  · exact Or.inl h_ab
  by_cases h_ac : a = c
  · exact Or.inr (Or.inl h_ac)
  -- Otherwise, use uniqueness of the *other* absolute point on a line through `a`.
  have h_unique :
      b = c :=
    unique_other_absPoint_on_line_through_absPoint_of_order_odd
      (C := C) (q := q) (horder := horder) (hq_odd := hq_odd)
      (p := a) (hp := ha) (hAbsPts := hAbsPts)
      (ℓ := ℓ) (hpℓ := haℓ)
      (p₁ := b) (hp₁_abs := hb) (hp₁ℓ := hbℓ)
        (hp₁_ne := by intro h; exact h_ab (h.symm))
      (p₂ := c) (hp₂_abs := hc) (hp₂ℓ := hcℓ)
        (hp₂_ne := by intro h; exact h_ac (h.symm))
  exact Or.inr (Or.inr h_unique)

/-- If the double of `x` (as a residue mod `v`) is represented by some `b ∈ B`,
then `x` is an absolute point for the negation polarity in the PDS geometry
from `B ⊆ ℕ` modulo `v`. -/
lemma mem_polarity_absolutePoints_pdsNegPolarity_of_exists_coe_eq_double
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hv3 : 3 ≤ v)
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite) (hcard : B.ncard = q + 1) (hq3 : 3 ≤ q + 1)
    (x : ZMod v)
    (hxx : ∃ b ∈ B, (b : ZMod v) = x + x) :
    x ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
      (pdsMembershipFlipped B v)
      (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
      (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3) := by
  classical
  -- convert the hypothesis to membership in the line `-x`
  have hxline : x ∈ pdsLine B v (-x) :=
    (mem_negLine_iff_exists_coe_eq_double B v x).2 hxx
  -- identify absolute points with `{x | x ∈ pdsLine B v (-x)}`
  simpa [polarity_absolutePoints_pdsNegPolarity_eq_negLine
           (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3,
         Set.mem_setOf_eq]
    using hxline

/-- If `1, 2, 4, 8 ∈ B`, then:
1. the points `1, 2, 4 : ZMod v` are **absolute** for the negation polarity, and
2. they lie on the **same line**, namely `pdsLine B v 0`. -/
lemma abs_1_2_4_and_collinear_of_mem_1_2_4_8
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hv3 : 3 ≤ v)
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite) (hcard : B.ncard = q + 1) (hq3 : 3 ≤ q + 1)
    (h1 : 1 ∈ B) (h2 : 2 ∈ B) (h4 : 4 ∈ B) (h8 : 8 ∈ B) :
    (1 : ZMod v) ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
      (pdsMembershipFlipped B v)
      (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
      (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
    ∧
    (2 : ZMod v) ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
      (pdsMembershipFlipped B v)
      (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
      (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
    ∧
    (4 : ZMod v) ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
      (pdsMembershipFlipped B v)
      (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
      (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
    ∧
    (1 : ZMod v) ∈ pdsLine B v 0
    ∧ (2 : ZMod v) ∈ pdsLine B v 0
    ∧ (4 : ZMod v) ∈ pdsLine B v 0 := by
  classical
  -- (A) absoluteness
  have h_abs1 :=
    mem_polarity_absolutePoints_pdsNegPolarity_of_exists_coe_eq_double
      (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3 (x := (1 : ZMod v))
      ⟨2, h2, by norm_num⟩
  have h_abs2 :=
    mem_polarity_absolutePoints_pdsNegPolarity_of_exists_coe_eq_double
      (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3 (x := (2 : ZMod v))
      ⟨4, h4, by norm_num⟩
  have h_abs4 :=
    mem_polarity_absolutePoints_pdsNegPolarity_of_exists_coe_eq_double
      (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3 (x := (4 : ZMod v))
      ⟨8, h8, by norm_num⟩
  -- (B) collinearity
  have h_on1 : (1 : ZMod v) ∈ pdsLine B v 0 := ⟨1, h1, by simp⟩
  have h_on2 : (2 : ZMod v) ∈ pdsLine B v 0 := ⟨2, h2, by simp⟩
  have h_on4 : (4 : ZMod v) ∈ pdsLine B v 0 := ⟨4, h4, by simp⟩
  exact ⟨h_abs1, h_abs2, h_abs4, h_on1, h_on2, h_on4⟩

/-- In the PDS projective plane from `B ⊆ ℕ` modulo `v` with `#B = q+1`,
the line `ℓ = 0` has exactly `q+1` points. -/
lemma pointCount_pdsLine_zero_eq_q_add_one
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite)
    (hcard : B.ncard = q + 1) :
    @Configuration.pointCount (ZMod v) (ZMod v)
      (pdsMembershipFlipped B v)
      (0 : ZMod v)
    = q + 1 := by
  classical
  -- From your line-size lemma:
  have h_line : (pdsLine B v (0 : ZMod v)).ncard = q + 1 :=
    ncard_pdsLine_of_card (B := B) (v := v) (q := q) hPDS hfin hcard (0 : ZMod v)

  -- Turn `Set.ncard` into `Fintype.card` for the subtype over the *explicit* predicate
  have hF :
      Fintype.card { p : ZMod v // p ∈ pdsLine B v (0 : ZMod v) } = q + 1 := by
    simpa using
      (Set.fintype_card_of_ncard_eq (s := pdsLine B v (0 : ZMod v)) (x := q + 1) h_line)

  -- Rewrite `pointCount` to that same `Fintype.card` by unfolding the PDS incidence
  simpa [Configuration.pointCount, Nat.card_eq_fintype_card,
         pdsMembershipFlipped, pdsMembership]
    using hF

/-- The projective plane `pdsProjectivePlane` built from a perfect difference set
`B ⊆ ℕ` modulo `v`, with `#B = q+1`, has order `q`. -/
lemma pdsProjectivePlane_order_eq
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hv3 : 3 ≤ v)
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite)
    (hcard : B.ncard = q + 1)
    (hq3 : 3 ≤ q + 1) :
    @Configuration.ProjectivePlane.order (ZMod v) (ZMod v)
      (pdsMembershipFlipped B v)
      (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
    = q := by
  classical
  -- put instances in scope
  letI : Membership (ZMod v) (ZMod v) := pdsMembershipFlipped B v
  letI : Configuration.ProjectivePlane (ZMod v) (ZMod v) :=
    pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3

  -- (1) Your concrete point count on ℓ = 0
  have h_pc0 :
      @Configuration.pointCount (ZMod v) (ZMod v)
        (pdsMembershipFlipped B v) (0 : ZMod v) = q + 1 :=
    pointCount_pdsLine_zero_eq_q_add_one
      (B := B) (v := v) (q := q) hPDS hfin hcard

  -- (2) General projective-plane identity: every line has `order + 1` points
  have h_pc0_eq :
      Configuration.pointCount (P := ZMod v) (l := (0 : ZMod v))
      = Configuration.ProjectivePlane.order (ZMod v) (ZMod v) + 1 :=
    Configuration.ProjectivePlane.pointCount_eq
      (P := ZMod v) (L := ZMod v) (l := (0 : ZMod v))

  -- (3) Compare and cancel `+ 1`
  have hsucc :
      Configuration.ProjectivePlane.order (ZMod v) (ZMod v) + 1 = q + 1 := by
    simpa [h_pc0] using h_pc0_eq.symm
  exact Nat.succ.inj hsucc

/-- In the PDS geometry from `B ⊆ ℕ` modulo `v`, if
- `IsPerfectDifferenceSetModulo B v`,
- `#B = q+1` with `3 ≤ q+1`,
- `q` is odd,
- and `1,2,4,8 ∈ B`,

then among the residues `1,2,4 : ZMod v` at least two are equal (so they cannot be
three *distinct* absolute points on the same line). -/
lemma two_of_one_two_four_equal_mod_v_of_mem_1_2_4_8
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hv3 : 3 ≤ v)
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite)
    (hcard : B.ncard = q + 1)
    (hq3 : 3 ≤ q + 1)
    (hq_odd : q % 2 = 1)
    (h1 : 1 ∈ B) (h2 : 2 ∈ B) (h4 : 4 ∈ B) (h8 : 8 ∈ B) :
    (1 : ZMod v) = 2 ∨ (1 : ZMod v) = 4 ∨ (2 : ZMod v) = 4 := by
  classical
  -- Put the PDS incidence and plane instances in scope.
  letI : Membership (ZMod v) (ZMod v) := pdsMembershipFlipped B v
  letI : Configuration.ProjectivePlane (ZMod v) (ZMod v) :=
    pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3

  -- `v` is odd from the PDS size relation.
  have hodd : v % 2 = 1 :=
    IsPerfectDifferenceSetModulo.mod_two_eq_one (B := B) (v := v) (q := q) hPDS hfin hcard

  -- Number of absolute points of the negation polarity is `q + 1`.
  have hAbsPtsCard :
      (polarity_absolutePoints
        (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)).ncard
      = q + 1 :=
    ncard_absolutePoints_pdsNegPolarity
      (B := B) (v := v) (q := q) hv3 hodd hPDS hfin hcard hq3

  -- `1,2,4` are absolute and lie on the same line (`ℓ = 0`).
  rcases
    abs_1_2_4_and_collinear_of_mem_1_2_4_8
      (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3 h1 h2 h4 h8
    with ⟨hAbs1, hAbs2, hAbs4, hℓ1, hℓ2, hℓ4⟩

  -- The PDS projective plane has order `q`.
  have horder :
      Configuration.ProjectivePlane.order (ZMod v) (ZMod v) = q :=
    pdsProjectivePlane_order_eq (B := B) (v := v) (q := q)
      hv3 hPDS hfin hcard hq3

  -- Apply the “no three distinct absolute points on a line (odd order)” lemma
  -- with C = pdsNegPolarity, ℓ = 0, and a=1, b=2, c=4.
  have :=
    no_three_distinct_absPoints_on_a_line_of_order_odd
      (P := ZMod v) (L := ZMod v)
      (C := pdsNegPolarity (B := B) (v := v) (q := q)
              hv3 hPDS hfin hcard hq3)
      (q := q)
      horder hq_odd hAbsPtsCard
      (0 : ZMod v)
      (a := (1 : ZMod v)) (b := (2 : ZMod v)) (c := (4 : ZMod v))
      hAbs1 hAbs2 hAbs4 hℓ1 hℓ2 hℓ4

  -- The lemma gives exactly the desired disjunction.
  exact this

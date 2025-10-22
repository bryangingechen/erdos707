import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.ZMod.Basic
import Erdos707.«02-PerfectDifferenceSets»

/- Start building up projective plane stuff. -/

/-- The translate of `B` by `x : ZMod v`, viewed as a subset of points `ZMod v`. -/
def pdsLine (B : Set ℤ) (v : ℕ) (x : ZMod v) : Set (ZMod v) :=
  {y | ∃ b ∈ B, y = ((b : ZMod v) + x)}

/-- Incidence: a point `p : ZMod v` is on the line indexed by `ℓ : ZMod v`
iff `p ∈ pdsLine B v ℓ`. -/
def pdsMembership (B : Set ℤ) (v : ℕ) : Membership (ZMod v) (ZMod v) :=
  ⟨fun p ℓ => p ∈ pdsLine B v ℓ⟩

/-- Incidence: a point `p : ZMod v` is on the line indexed by `ℓ : ZMod v`
iff `p ∈ pdsLine B v ℓ`.  Except the order of the arguments is flipped.
I do not understand why this is helpful yet alone seemingly necessary. -/
def pdsMembershipFlipped (B : Set ℤ) (v : ℕ) : Membership (ZMod v) (ZMod v) :=
  ⟨fun ℓ p => p ∈ pdsLine B v ℓ⟩

/-- Membership in a translate as a “difference” test:
`s ∈ (B + t)` iff `s - t` is the residue of some `b ∈ B`. -/
lemma mem_pdsLine_iff_sub_coe_mem
    (B : Set ℤ) (v : ℕ) (s t : ZMod v) :
    s ∈ pdsLine B v t ↔ ∃ b ∈ B, (s - t : ZMod v) = (b : ZMod v) := by
  classical
  constructor
  · intro h
    rcases h with ⟨b, hbB, hs⟩
    refine ⟨b, hbB, ?_⟩
    -- from `s = b + t` deduce `s - t = b`
    simp [hs, sub_eq_add_neg, add_comm, add_assoc]
  · intro h
    rcases h with ⟨b, hbB, hst⟩
    -- from `s - t = b` deduce `s = b + t`
    have := congrArg (fun z => z + t) hst
    -- close the goal `s = (b : ZMod v) + t`
    refine ⟨b, hbB, ?_⟩
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this

/-- Same statement phrased as membership in the image of `B` under the coercion `ℕ → ZMod v`. -/
lemma mem_pdsLine_iff_sub_mem_image
    (B : Set ℤ) (v : ℕ) (s t : ZMod v) :
    s ∈ pdsLine B v t ↔
      (s - t : ZMod v) ∈ (Set.image (fun b : ℤ => (b : ZMod v)) B) := by
  classical
  constructor
  · intro h
    rcases (mem_pdsLine_iff_sub_coe_mem B v s t).1 h with ⟨b, hb, hst⟩
    -- `Set.mem_image`: x ∈ f '' B ↔ ∃ b ∈ B, f b = x
    exact ⟨b, hb, hst.symm⟩
  · intro h
    rcases h with ⟨b, hb, hst⟩
    -- convert `↑b = s - t` to `s - t = ↑b`
    exact (mem_pdsLine_iff_sub_coe_mem B v s t).2 ⟨b, hb, hst.symm⟩

/-- If `B` is a perfect difference set modulo `v` and `v ≥ 3`, then
for every translate `x : ZMod v` there exists a point not on the line `pdsLine B v x`.

*Proof idea:* if `0,1,2` were all on the line `x`, then
`(1-x) - (0-x) = (2-x) - (1-x) = 1`, giving two distinct pairs from `B.offDiag`
mapping to the same nonzero residue `1` under the PDS bijection. -/
lemma exists_point_not_on_pdsLine
  {B : Set ℤ} {v : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v) (hv : 3 ≤ v) :
  ∀ x : ZMod v, ∃ y : ZMod v, y ∉ pdsLine B v x := by
  classical
  -- nontriviality of `ZMod v` (needed to use `zero_ne_one`)
  haveI : Fact (1 < v) := ⟨lt_of_lt_of_le (by decide : 1 < 3) hv⟩
  intro x
  -- assume all points are on the line (contradiction)
  by_contra hAll
  have hAll' : ∀ y : ZMod v, y ∈ pdsLine B v x := by
    intro y
    -- from `¬ ∃ y, y ∉ L` get `∀ y, ¬ (y ∉ L)`, then remove double negation
    exact not_not.mp ((not_exists.mp hAll) y)

  have hx0 : (0 : ZMod v) ∈ pdsLine B v x := hAll' 0
  have hx1 : (1 : ZMod v) ∈ pdsLine B v x := hAll' 1
  have hx2 : (2 : ZMod v) ∈ pdsLine B v x := hAll' 2

  -- pick preimages in `B` for `0-x`, `1-x`, `2-x`
  rcases (mem_pdsLine_iff_sub_coe_mem B v (0 : ZMod v) x).1 hx0 with ⟨b0, hb0B, h0⟩
  rcases (mem_pdsLine_iff_sub_coe_mem B v (1 : ZMod v) x).1 hx1 with ⟨b1, hb1B, h1⟩
  rcases (mem_pdsLine_iff_sub_coe_mem B v (2 : ZMod v) x).1 hx2 with ⟨b2, hb2B, h2⟩

  -- (1 - x) - (0 - x) = 1
  have diff10 : ((b1 : ZMod v) - (b0 : ZMod v)) = 1 := by
    -- First cancel `x` on both sides to get `(1 - 0)`
    have hsub :
        ((1 : ZMod v) - x) - ((0 : ZMod v) - x)
          = (1 : ZMod v) - 0 := by
      simp [sub_eq_add_neg, add_comm]
    -- Then `(1 - 0) = 1`
    have : ((1 : ZMod v) - x) - ((0 : ZMod v) - x) = 1 := by
      simp
    -- Substitute the witnesses `h1, h0`
    simpa [h1, h0] using this

  -- (2 - x) - (1 - x) = 1
  have diff21 : ((b2 : ZMod v) - (b1 : ZMod v)) = 1 := by
    -- First cancel `x` on both sides to get `(2 - 1)`
    have hsub :
        ((2 : ZMod v) - x) - ((1 : ZMod v) - x)
          = (2 : ZMod v) - 1 := by
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    -- Then `(2 - 1) = 1`
    have : ((2 : ZMod v) - x) - ((1 : ZMod v) - x) = 1 := by
      -- turn the RHS `(2 - 1)` into `1`
      simpa using hsub.trans (by
        -- `norm_num` proves `((2 : ZMod v) - (1 : ZMod v)) = 1`
        norm_num)
    -- Substitute the witnesses `h2, h1`
    simpa [h2, h1] using this

  -- show the two ordered pairs are in `B.offDiag`
  have hb10ne : b1 ≠ b0 := by
    intro hEq
    -- then `((b1:ZMod v) - (b0:ZMod v)) = 0`, contradicting `= 1`
    have : ((b1 : ZMod v) - (b0 : ZMod v)) = 0 := by simp [hEq]
    have : (1 : ZMod v) = 0 := by simpa [this] using diff10.symm
    exact (one_ne_zero : (1 : ZMod v) ≠ 0) this
  have hb21ne : b2 ≠ b1 := by
    intro hEq
    have : ((b2 : ZMod v) - (b1 : ZMod v)) = 0 := by simp [hEq]
    have : (1 : ZMod v) = 0 := by simpa [this] using diff21.symm
    exact (one_ne_zero : (1 : ZMod v) ≠ 0) this

  have hp10 : (b1, b0) ∈ B.offDiag := by exact ⟨hb1B, hb0B, hb10ne⟩
  have hp21 : (b2, b1) ∈ B.offDiag := by exact ⟨hb2B, hb1B, hb21ne⟩

  -- injectivity on `B.offDiag` (from the PDS bijection)
  rcases h with ⟨hMaps, hInj, hSurj⟩
  have : (b1, b0) = (b2, b1) := by
    -- both pairs map to `1`, so injectivity forces equality
    apply hInj hp10 hp21
    simp [diff10, diff21]
  -- but then `b0 = b1`, contradicting `hb10ne`
  exact hb10ne (by cases this; rfl)

/-- If `B` is a perfect difference set modulo `v` and `v ≥ 3`, then
for every point `p : ZMod v` there exists a line (some translate `ℓ : ZMod v`)
that does **not** contain `p`.

*Proof idea:* Consider the three lines indexed by `0,1,2`. If a point `p`
lay on all three, then `(p-0), (p-1), (p-2)` are residues of elements of `B`,
and
`(p-0) - (p-1) = 1 = (p-1) - (p-2)`, giving two distinct pairs of `B.offDiag`
that map to the same nonzero residue `1`, contradicting injectivity of the PDS bijection. -/
lemma exists_line_not_through_point
  {B : Set ℤ} {v : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v) (hv : 3 ≤ v) :
  ∀ p : ZMod v, ∃ ℓ : ZMod v, p ∉ pdsLine B v ℓ := by
  classical
  -- ensure `1 ≠ 0` in `ZMod v`
  haveI : Fact (1 < v) := ⟨lt_of_lt_of_le (by decide : 1 < 3) hv⟩
  intro p
  -- Suppose, towards a contradiction, that `p` lies on every line.
  by_contra hAll
  have hAll' : ∀ ℓ : ZMod v, p ∈ pdsLine B v ℓ := by
    intro ℓ
    exact not_not.mp ((not_exists.mp hAll) ℓ)

  -- Membership on the three lines 0,1,2
  have hp0 : p ∈ pdsLine B v (0 : ZMod v) := hAll' 0
  have hp1 : p ∈ pdsLine B v (1 : ZMod v) := hAll' 1
  have hp2 : p ∈ pdsLine B v (2 : ZMod v) := hAll' 2

  -- Choose preimages in `B`:
  rcases (mem_pdsLine_iff_sub_coe_mem B v p 0).1 hp0 with ⟨b0, hb0B, h0⟩
  rcases (mem_pdsLine_iff_sub_coe_mem B v p 1).1 hp1 with ⟨b1, hb1B, h1⟩
  rcases (mem_pdsLine_iff_sub_coe_mem B v p 2).1 hp2 with ⟨b2, hb2B, h2⟩

  -- Differences are both `1`:
  have diff01 : ((b0 : ZMod v) - (b1 : ZMod v)) = 1 := by
    have : ((p : ZMod v) - 0) - (p - 1) = (1 : ZMod v) := by
      simp [sub_eq_add_neg, add_comm]
    simpa [h0, h1] using this
  -- (p - 1) - (p - 2) = 1
  have diff12 : ((b1 : ZMod v) - (b2 : ZMod v)) = 1 := by
    -- cancel `p` on both sides to get `(-1) + 2`
    have hsub :
        (p - 1) - (p - 2) = ((-1 : ZMod v) + 2) := by
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    -- then `(-1) + 2 = 1`
    have : (p - 1) - (p - 2) = 1 := by
      simpa using hsub.trans (by norm_num)
    -- Substitute the witnesses `h1, h2`
    simpa [h1, h2] using this

  -- Show these pairs are in `B.offDiag`
  have hb01ne : b0 ≠ b1 := by
    intro hEq; have : ((b0 : ZMod v) - (b1 : ZMod v)) = 0 := by simp [hEq]
    have : (1 : ZMod v) = 0 := by simpa [this] using diff01.symm
    exact (one_ne_zero : (1 : ZMod v) ≠ 0) this
  have hb12ne : b1 ≠ b2 := by
    intro hEq; have : ((b1 : ZMod v) - (b2 : ZMod v)) = 0 := by simp [hEq]
    have : (1 : ZMod v) = 0 := by simpa [this] using diff12.symm
    exact (one_ne_zero : (1 : ZMod v) ≠ 0) this

  have hp01 : (b0, b1) ∈ B.offDiag := ⟨hb0B, hb1B, hb01ne⟩
  have hp12 : (b1, b2) ∈ B.offDiag := ⟨hb1B, hb2B, hb12ne⟩

  -- Injectivity of the PDS map on `B.offDiag` gives a contradiction
  rcases h with ⟨_maps, inj, _surj⟩
  have : (b0, b1) = (b1, b2) := by
    apply inj hp01 hp12
    -- both images are `1`
    simp [diff01, diff12]
  -- then `b0 = b1`, contradicting `hb01ne`
  exact hb01ne (by cases this; rfl)

/-- (PDS analog of “if two points lie on two lines, then either the points coincide
or the lines coincide”.) -/
lemma pds_points_lines_collapse
  {B : Set ℤ} {v : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v)
  {p₁ p₂ l₁ l₂ : ZMod v}
  (hp1l1 : p₁ ∈ pdsLine B v l₁)
  (hp2l1 : p₂ ∈ pdsLine B v l₁)
  (hp1l2 : p₁ ∈ pdsLine B v l₂)
  (hp2l2 : p₂ ∈ pdsLine B v l₂) :
  p₁ = p₂ ∨ l₁ = l₂ := by
  classical
  by_cases hp : p₁ = p₂
  · exact Or.inl hp
  · -- We will show `l₁ = l₂`.
    -- Pick the witnesses in `B` for the four memberships.
    rcases (mem_pdsLine_iff_sub_coe_mem B v p₁ l₁).1 hp1l1 with ⟨b11, hb11B, h11⟩
    rcases (mem_pdsLine_iff_sub_coe_mem B v p₂ l₁).1 hp2l1 with ⟨b21, hb21B, h21⟩
    rcases (mem_pdsLine_iff_sub_coe_mem B v p₁ l₂).1 hp1l2 with ⟨b12, hb12B, h12⟩
    rcases (mem_pdsLine_iff_sub_coe_mem B v p₂ l₂).1 hp2l2 with ⟨b22, hb22B, h22⟩

    -- The two off-diagonal pairs we will compare:
    have hb11_ne_b21 : b11 ≠ b21 := by
      intro hEq
      -- then `(p₁ - l₁) - (p₂ - l₁) = 0` ⇒ `p₁ - p₂ = 0` ⇒ `p₁ = p₂`
      have h0 : ((p₁ - l₁) - (p₂ - l₁) : ZMod v) = 0 := by
        simp [h11, h21, hEq]
      have : (p₁ - p₂ : ZMod v) = 0 := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h0
      exact hp (sub_eq_zero.mp this)
    have hb12_ne_b22 : b12 ≠ b22 := by
      intro hEq
      have h0 : ((p₁ - l₂) - (p₂ - l₂) : ZMod v) = 0 := by
        simp [h12, h22, hEq]
      have : (p₁ - p₂ : ZMod v) = 0 := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h0
      exact hp (sub_eq_zero.mp this)

    have hpair1 : (b11, b21) ∈ B.offDiag := ⟨hb11B, hb21B, hb11_ne_b21⟩
    have hpair2 : (b12, b22) ∈ B.offDiag := ⟨hb12B, hb22B, hb12_ne_b22⟩

    -- Under the PDS map, both pairs land at the same residue `(p₁ - p₂)`.
    have him1 :
        ((b11 : ZMod v) - (b21 : ZMod v)) = (p₁ - p₂ : ZMod v) := by
      -- `((p₁ - l₁) - (p₂ - l₁)) = (p₁ - p₂)`
      have : ((p₁ - l₁) - (p₂ - l₁) : ZMod v) = (p₁ - p₂) := by
        simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      simpa [h11, h21] using this
    have him2 :
        ((b12 : ZMod v) - (b22 : ZMod v)) = (p₁ - p₂ : ZMod v) := by
      have : ((p₁ - l₂) - (p₂ - l₂) : ZMod v) = (p₁ - p₂) := by
        simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      simpa [h12, h22] using this
    have himEq :
        ((b11 : ZMod v) - (b21 : ZMod v)) = ((b12 : ZMod v) - (b22 : ZMod v)) :=
      him1.trans him2.symm

    -- Use injectivity on `B.offDiag`
    rcases h with ⟨_maps, hinj, _surj⟩
    have hPairsEq : (b11, b21) = (b12, b22) := by
      apply hinj hpair1 hpair2
      simpa using himEq

    -- From equality of pairs we had `(p₁ - l₁) = (p₁ - l₂)`. Cancel `p₁` on the left.
    have hpl : (p₁ - l₁ : ZMod v) = p₁ - l₂ := by
      cases hPairsEq
      simp [h11, h12]
    -- Add `-p₁` to both sides: `-p₁ + (p₁ - l₁) = -p₁ + (p₁ - l₂)`
    have hneg :
        (-p₁ + (p₁ - l₁) : ZMod v) = -p₁ + (p₁ - l₂) :=
      congrArg (fun z : ZMod v => -p₁ + z) hpl
    -- This simplifies to `-l₁ = -l₂`
    have hneg' : (-l₁ : ZMod v) = -l₂ := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hneg
    -- Hence `l₁ = l₂`
    have hl : l₁ = l₂ := by
      simpa using (neg_injective hneg')
    exact Or.inr hl

/-- If `B` is a perfect difference set modulo `v` and `x₁ ≠ x₂`, then there exists
a `y : ZMod v` lying on both `pdsLine B v x₁` and `pdsLine B v x₂`. -/
lemma exists_point_on_both_pdsLines
  {B : Set ℤ} {v : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v)
  {x₁ x₂ : ZMod v} (hneq : x₁ ≠ x₂) :
  ∃ y : ZMod v, y ∈ pdsLine B v x₁ ∧ y ∈ pdsLine B v x₂ := by
  classical
  rcases h with ⟨_maps, hinj, hsurj⟩
  -- `x₂ - x₁` is a nonzero residue (since `x₁ ≠ x₂`)
  have hxne : (x₂ - x₁ : ZMod v) ≠ 0 := by
    intro h0
    -- add `x₁` to both sides
    have := congrArg (fun z : ZMod v => z + x₁) h0
    -- we got `x₂ = x₁`; flip it to contradict `hneq : x₁ ≠ x₂`
    exact hneq (by simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this.symm)
  have hxmem : (x₂ - x₁ : ZMod v) ∈ {x : ZMod v | x ≠ 0} := by simpa using hxne

  -- Surjectivity gives a pair `(a,b) ∈ B.offDiag` with `a - b = x₂ - x₁`
  rcases hsurj hxmem with ⟨⟨a, b⟩, hpair, hdiff⟩
  rcases hpair with ⟨haB, hbB, hneab⟩

  -- Define the common point
  let y : ZMod v := (b : ZMod v) + x₂

  -- Show `y` lies on the `x₂`-line (witness `b`)
  have hy₂ : y ∈ pdsLine B v x₂ := by
    exact ⟨b, hbB, rfl⟩

  -- Show `y` lies on the `x₁`-line (witness `a`)
  have hy₁ : y ∈ pdsLine B v x₁ := by
    -- compute `y - x₁ = b + (x₂ - x₁) = b + (a - b) = a`
    have : (y - x₁ : ZMod v) = (a : ZMod v) := by
      -- first expand `y - x₁` to `b + (x₂ - x₁)`
      have hyx1 : (y - x₁ : ZMod v) = (b : ZMod v) + (x₂ - x₁) := by
        simp [y, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      -- rewrite `x₂ - x₁` using `hdiff : (a - b) = (x₂ - x₁)`
      have hyx1' : (y - x₁ : ZMod v) = (b : ZMod v) + ((a : ZMod v) - (b : ZMod v)) := by
        simpa [hdiff] using hyx1
      -- simplify `b + (a - b)` to `a`
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hyx1'
    exact (mem_pdsLine_iff_sub_coe_mem B v y x₁).2 ⟨a, haB, this⟩

  exact ⟨y, hy₁, hy₂⟩

noncomputable def pdsCommonPoint
  {B : Set ℤ} {v : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v)
  (x₁ x₂ : ZMod v) (hneq : x₁ ≠ x₂) : ZMod v :=
  Classical.choose (exists_point_on_both_pdsLines (B := B) (v := v) h (x₁ := x₁) (x₂ := x₂) hneq)

/-- The chosen point lies on both lines. -/
lemma pdsCommonPoint_mem_both
  {B : Set ℤ} {v : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v)
  {x₁ x₂ : ZMod v} (hneq : x₁ ≠ x₂) :
  pdsCommonPoint (B := B) (v := v) h x₁ x₂ hneq ∈ pdsLine B v x₁ ∧
  pdsCommonPoint (B := B) (v := v) h x₁ x₂ hneq ∈ pdsLine B v x₂ := by
  classical
  -- Unpack the witnesses from `exists_point_on_both_pdsLines`
  simpa [pdsCommonPoint] using
    Classical.choose_spec (exists_point_on_both_pdsLines
      (B := B) (v := v) h (x₁ := x₁) (x₂ := x₂) hneq)

/-- If `B` is a perfect difference set modulo `v` and `x₁ ≠ x₂` are points in `ZMod v`,
then there exists a line (some translate `y : ZMod v`) containing both points. -/
lemma exists_pdsLine_through_two_points
  {B : Set ℤ} {v : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v)
  {x₁ x₂ : ZMod v} (hneq : x₁ ≠ x₂) :
  ∃ y : ZMod v, x₁ ∈ pdsLine B v y ∧ x₂ ∈ pdsLine B v y := by
  classical
  rcases h with ⟨_maps, _inj, hsurj⟩
  -- `x₁ - x₂` is nonzero
  have hxne : (x₁ - x₂ : ZMod v) ≠ 0 := by
    intro h0
    -- add `x₂` to both sides; this gives `x₁ = x₂`
    have := congrArg (fun z : ZMod v => z + x₂) h0
    exact hneq (by simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this)
  have hxmem : (x₁ - x₂ : ZMod v) ∈ {x : ZMod v | x ≠ 0} := by simpa using hxne

  -- Surjectivity: pick `(a,b) ∈ B.offDiag` with `a - b = x₁ - x₂`
  rcases hsurj hxmem with ⟨⟨a, b⟩, hpair, hdiff⟩
  rcases hpair with ⟨haB, hbB, _hneab⟩

  -- Define the line index
  let y : ZMod v := (x₂ : ZMod v) - (b : ZMod v)

  -- Show `x₂` lies on `pdsLine B v y` (witness `b`)
  have hx2 : x₂ ∈ pdsLine B v y := by
    -- since `(x₂ - y) = b`
    refine (mem_pdsLine_iff_sub_coe_mem B v x₂ y).2 ?_
    have : (x₂ - y : ZMod v) = (b : ZMod v) := by
      simp [y, sub_eq_add_neg]
    exact ⟨b, hbB, this⟩

  -- Show `x₁` lies on `pdsLine B v y` (witness `a`)
  have hx1 : x₁ ∈ pdsLine B v y := by
    -- compute `(x₁ - y) = b + (x₁ - x₂) = b + (a - b) = a`
    refine (mem_pdsLine_iff_sub_coe_mem B v x₁ y).2 ?_
    have hstep : (x₁ - y : ZMod v) = (b : ZMod v) + (x₁ - x₂) := by
      simp [y, sub_eq_add_neg, add_left_comm]
    have hstep' :
        (x₁ - y : ZMod v) = (b : ZMod v) + ((a : ZMod v) - (b : ZMod v)) := by
      simpa [hdiff] using hstep
    have : (x₁ - y : ZMod v) = (a : ZMod v) := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hstep'
    exact ⟨a, haB, this⟩

  exact ⟨y, hx1, hx2⟩

/-- A chosen common line through two distinct points `x₁, x₂`:
we pick `y` from the existence lemma with `x₁, x₂ ∈ pdsLine B v y`. -/
noncomputable def pdsCommonLine
  {B : Set ℤ} {v : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v)
  (x₁ x₂ : ZMod v) (hneq : x₁ ≠ x₂) : ZMod v :=
  Classical.choose (exists_pdsLine_through_two_points
    (B := B) (v := v) h (x₁ := x₁) (x₂ := x₂) hneq)

/-- The chosen common line contains both points. -/
lemma pdsCommonLine_mem_both
  {B : Set ℤ} {v : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v)
  {x₁ x₂ : ZMod v} (hneq : x₁ ≠ x₂) :
  x₁ ∈ pdsLine B v (pdsCommonLine (B := B) (v := v) h x₁ x₂ hneq) ∧
  x₂ ∈ pdsLine B v (pdsCommonLine (B := B) (v := v) h x₁ x₂ hneq) := by
  classical
  -- Directly unpack the witnesses from the existence lemma.
  simpa [pdsCommonLine] using
    Classical.choose_spec
      (exists_pdsLine_through_two_points (B := B) (v := v) h (x₁ := x₁) (x₂ := x₂) hneq)

/-- In a PDS, the coercion `ℕ → ZMod v` is injective on `B`. -/
lemma coe_injOn_of_pds {B : Set ℤ} {v : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v) :
  Set.InjOn (fun b : ℤ => (b : ZMod v)) B := by
  classical
  intro b1 hb1 b2 hb2 hcoe
  by_contra hneq
  rcases h with ⟨hMaps, _hinj, _hsurj⟩
  have hpair : (b1, b2) ∈ B.offDiag := ⟨hb1, hb2, hneq⟩
  -- image of (b1,b2) is nonzero
  have hx : (↑b1 - ↑b2 : ZMod v) ∈ {x : ZMod v | x ≠ 0} := hMaps hpair
  have hne0 : (↑b1 - ↑b2 : ZMod v) ≠ 0 := by simpa using hx
  -- but equal residues give zero difference
  have heq0 : (↑b1 - ↑b2 : ZMod v) = 0 := by simp [hcoe]
  exact hne0 heq0

/-- Each line has exactly `q+1` points (and hence at least three when `q ≥ 2`). -/
lemma ncard_pdsLine_of_card
  {B : Set ℤ} {v q : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v)
  (hfin : B.Finite) (hcard : B.ncard = q + 1)
  (ℓ : ZMod v) :
  (pdsLine B v ℓ).ncard = q + 1 := by
  classical
  -- 1) `pdsLine` is the image of `B` by translation `b ↦ ↑b + ℓ`.
  have himg : pdsLine B v ℓ = (fun b : ℤ => (b : ZMod v) + ℓ) '' B := by
    ext y; constructor
    · rintro ⟨b, hbB, rfl⟩; exact ⟨b, hbB, rfl⟩
    · rintro ⟨b, hbB, rfl⟩; exact ⟨b, hbB, rfl⟩

  -- 2) Translation is injective on `B`.
  have hinj : Set.InjOn (fun b : ℤ => (b : ZMod v) + ℓ) B := by
    intro b1 hb1 b2 hb2 hsum
    have : (b1 : ZMod v) = (b2 : ZMod v) := by
      have := congrArg (fun z : ZMod v => z - ℓ) hsum
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    exact (coe_injOn_of_pds (B := B) (v := v) h) hb1 hb2 this

  -- 3) A `BijOn` between `B` and `pdsLine B v ℓ`.
  have hbij : B.BijOn (fun b : ℤ => (b : ZMod v) + ℓ) (pdsLine B v ℓ) := by
    refine ⟨?maps, hinj, ?surj⟩
    · intro b hbB; exact ⟨b, hbB, rfl⟩
    · intro y hy; rcases hy with ⟨b, hbB, rfl⟩; exact ⟨b, hbB, rfl⟩

  -- 4) Pass to finsets and compare `card`s.
  have hfinLine : (pdsLine B v ℓ).Finite := by
    simpa [himg] using hfin.image (fun b : ℤ => (b : ZMod v) + ℓ)

  set s : Finset ℤ := hfin.toFinset
  set t : Finset (ZMod v) := hfinLine.toFinset

  have hB_coe : (↑s : Set ℤ) = B := hfin.coe_toFinset
  have hL_coe : (↑t : Set (ZMod v)) = pdsLine B v ℓ := hfinLine.coe_toFinset

  -- Transport the bijection to the coerced finsets.
  have hbij' :
      (↑s : Set ℤ).BijOn (fun b : ℤ => (b : ZMod v) + ℓ) (↑t : Set (ZMod v)) := by
    simpa [hB_coe, hL_coe] using hbij

  -- Equal `card`s of those finsets (correct usage of `finsetCard_eq`).
  have hcards : s.card = t.card :=
    Set.BijOn.finsetCard_eq
      (e  := fun b : ℤ => (b : ZMod v) + ℓ)
      (he := hbij')

  /- 5) Convert back to `ncard` explicitly (avoid brittle `simpa`). -/
  -- For the line:
  have h_line_ncard : (pdsLine B v ℓ).ncard = t.card := by
    -- First do it for `↑t`, then rewrite using `hL_coe`.
    have : (↑t : Set (ZMod v)).ncard = t.card := by
      simp [Set.ncard_eq_toFinset_card]
    simpa [hL_coe] using this

  -- For `B`:
  have h_B_ncard : B.ncard = s.card := by
    -- First do it for `↑s`, then rewrite using `hB_coe`.
    have : (↑s : Set ℤ).ncard = s.card := by
      simp [Set.ncard_eq_toFinset_card]
    simpa [hB_coe] using this

  -- Now `(pdsLine …).ncard = s.card` and hence equals `B.ncard`.
  have hEq : (pdsLine B v ℓ).ncard = B.ncard := by
    have : (pdsLine B v ℓ).ncard = s.card := by
      simpa [hcards] using h_line_ncard
    simpa [h_B_ncard] using this

  -- Conclude with `B.ncard = q+1`.
  simpa [hEq] using hcard

/-- In a PDS, no line contains the three points `0, 1, 2` (provided `v ≥ 3`). -/
lemma not012_on_same_pdsLine
  {B : Set ℤ} {v : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v) (hv : 3 ≤ v) (ℓ : ZMod v) :
  ¬ ((0 : ZMod v) ∈ pdsLine B v ℓ ∧
     (1 : ZMod v) ∈ pdsLine B v ℓ ∧
     (2 : ZMod v) ∈ pdsLine B v ℓ) := by
  classical
  -- ensure `1 ≠ 0` in `ZMod v`
  haveI : Fact (1 < v) := ⟨lt_of_lt_of_le (by decide : 1 < 3) hv⟩
  rcases h with ⟨_maps, hinj, _surj⟩
  intro h012
  rcases h012 with ⟨h0, h1, h2⟩
  rcases (mem_pdsLine_iff_sub_coe_mem B v (0 : ZMod v) ℓ).1 h0 with ⟨b0, hb0B, h0eq⟩
  rcases (mem_pdsLine_iff_sub_coe_mem B v (1 : ZMod v) ℓ).1 h1 with ⟨b1, hb1B, h1eq⟩
  rcases (mem_pdsLine_iff_sub_coe_mem B v (2 : ZMod v) ℓ).1 h2 with ⟨b2, hb2B, h2eq⟩
  -- (1 - ℓ) - (0 - ℓ) = 1  ⇒  (b1 - b0) = 1
  have diff10 : ((b1 : ZMod v) - (b0 : ZMod v)) = 1 := by
    have : ((1 : ZMod v) - ℓ) - ((0 : ZMod v) - ℓ) = 1 := by
      have hsub : ((1 : ZMod v) - ℓ) - ((0 : ZMod v) - ℓ) = (1 : ZMod v) - 0 := by
        simp [sub_eq_add_neg, add_comm]
      simp
    simpa [h1eq, h0eq] using this
  -- (2 - ℓ) - (1 - ℓ) = 1  ⇒  (b2 - b1) = 1
  have diff21 : ((b2 : ZMod v) - (b1 : ZMod v)) = 1 := by
    have hsub : ((2 : ZMod v) - ℓ) - ((1 : ZMod v) - ℓ) = (2 : ZMod v) - 1 := by
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    have : ((2 : ZMod v) - ℓ) - ((1 : ZMod v) - ℓ) = 1 := by
      simpa using hsub.trans (by norm_num)
    simpa [h2eq, h1eq] using this
  -- So both pairs are in `B.offDiag`
  have hb10ne : b1 ≠ b0 := by
    intro hEq
    have : ((b1 : ZMod v) - (b0 : ZMod v)) = 0 := by simp [hEq]
    have : (1 : ZMod v) = 0 := by simpa [this] using diff10.symm
    exact (one_ne_zero : (1 : ZMod v) ≠ 0) this
  have hb21ne : b2 ≠ b1 := by
    intro hEq
    have : ((b2 : ZMod v) - (b1 : ZMod v)) = 0 := by simp [hEq]
    have : (1 : ZMod v) = 0 := by simpa [this] using diff21.symm
    exact (one_ne_zero : (1 : ZMod v) ≠ 0) this
  have hp10 : (b1, b0) ∈ B.offDiag := ⟨hb1B, hb0B, hb10ne⟩
  have hp21 : (b2, b1) ∈ B.offDiag := ⟨hb2B, hb1B, hb21ne⟩
  -- Injectivity of the PDS map forces these ordered pairs equal,
  -- contradicting `b1 ≠ b0`.
  have : (b1, b0) = (b2, b1) := by
    apply hinj hp10 hp21
    simp [diff10, diff21]
  exact hb10ne (by cases this; rfl)

/-- If a PDS has `|B| = q+1 ≥ 3`, then any line containing both `0` and `1`
contains a third point different from `0` and `1`. -/
lemma exists_third_point_on_line_with_0_1
  {B : Set ℤ} {v q : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v)
  (hfin : B.Finite) (hcard : B.ncard = q + 1) (hq3 : 3 ≤ q + 1)
  {ℓ : ZMod v}
  (h0 : (0 : ZMod v) ∈ pdsLine B v ℓ)
  (h1 : (1 : ZMod v) ∈ pdsLine B v ℓ) :
  ∃ p : ZMod v, p ∈ pdsLine B v ℓ ∧ p ≠ 0 ∧ p ≠ 1 := by
  classical
  -- The line is finite (image of a finite set).
  have hfinL : (pdsLine B v ℓ).Finite := by
    -- one way: `pdsLine` is an image of `B` under `b ↦ (b : ZMod v) + ℓ`
    have : pdsLine B v ℓ = (fun b : ℤ => (b : ZMod v) + ℓ) '' B := by
      ext y; constructor
      · rintro ⟨b, hbB, rfl⟩; exact ⟨b, hbB, rfl⟩
      · rintro ⟨b, hbB, rfl⟩; exact ⟨b, hbB, rfl⟩
    simpa [this] using hfin.image (fun b : ℤ => (b : ZMod v) + ℓ)

  -- Work with the finset of that line.
  let T : Finset (ZMod v) := hfinL.toFinset
  have hTset : (↑T : Set (ZMod v)) = pdsLine B v ℓ := hfinL.coe_toFinset

  -- >>> FIXED PART: turn the `ncard` statement into `T.card = q+1`.
  have hTcard : T.card = q + 1 := by
    have hline : (pdsLine B v ℓ).ncard = q + 1 :=
      ncard_pdsLine_of_card (B := B) (v := v) (q := q) h hfin hcard ℓ
    -- rewrite to the coerced finset-set, then use `ncard_eq_toFinset_card`
    have : ((↑T : Set (ZMod v))).ncard = q + 1 := by
      simpa [hTset] using hline
    simpa [Set.ncard_eq_toFinset_card] using this
  -- <<<

  -- 0 and 1 are in the finset `T` (coercion-to-set then `Finset.mem_coe`)
  have h0T : (0 : ZMod v) ∈ T := by
    have : (0 : ZMod v) ∈ (↑T : Set (ZMod v)) := by simpa [hTset] using h0
    simpa using this
  have h1T : (1 : ZMod v) ∈ T := by
    have : (1 : ZMod v) ∈ (↑T : Set (ZMod v)) := by simpa [hTset] using h1
    simpa using this

  -- From `hTcard : T.card = q+1` and `hq3 : 3 ≤ q+1` we get `3 ≤ T.card`.
  have hT_ge3 : 3 ≤ T.card := by simpa [hTcard] using hq3

  -- Case split on `1 = 0`.
  by_cases h10 : (1 : ZMod v) = 0
  · -- Then `1 = 0`. Since `T.card ≥ 3`, `T.erase 0` has at least 2 elements.
    have hU : (T.erase 0).card + 1 = T.card := T.card_erase_add_one h0T
    have hU_ge2 : 2 ≤ (T.erase 0).card := by
      -- 3 ≤ T.card = (T.erase 0).card + 1  ⇒  2 ≤ (T.erase 0).card
      have : 3 ≤ (T.erase 0).card + 1 := by simpa [hU] using hT_ge3
      exact (Nat.succ_le_succ_iff.mp this)
    -- hence nonempty; pick p ∈ T.erase 0
    have hU_pos : 0 < (T.erase 0).card := lt_of_lt_of_le (by decide : 0 < 2) hU_ge2
    obtain ⟨p, hpU⟩ := Finset.card_pos.mp hU_pos
    have hpT   : p ∈ T := (Finset.mem_erase.mp hpU).2
    have hp_ne0 : p ≠ 0 := (Finset.mem_erase.mp hpU).1
    refine ⟨p, ?_, hp_ne0, ?_⟩
    · -- turn `p ∈ T` into `p ∈ (↑T : Set _)`, then rewrite by `hTset`
      have hpT_set : p ∈ (↑T : Set (ZMod v)) := by simpa using hpT
      simpa [hTset] using hpT_set
    · -- since `1 = 0`, `p ≠ 1` as well
      simpa [h10] using hp_ne0

  · -- Now the main case: `1 ≠ 0`. Then both are distinct elements of `T`.
    have h10' : (1 : ZMod v) ≠ 0 := h10
    -- First erase 0: still at least 2 elements.
    have hU : (T.erase 0).card + 1 = T.card := T.card_erase_add_one h0T
    have hU_ge2 : 2 ≤ (T.erase 0).card := by
      have : 3 ≤ (T.erase 0).card + 1 := by simpa [hU] using hT_ge3
      exact (Nat.succ_le_succ_iff.mp this)
    -- 1 is still in `T.erase 0` since `1 ≠ 0`.
    have h1_in_U : (1 : ZMod v) ∈ T.erase 0 := by
      simp [Finset.mem_erase, h10', h1T]
    -- Erase 1 too: now at least 1 element remains because T.card ≥ 3.
    have hV : ((T.erase 0).erase 1).card + 1 = (T.erase 0).card :=
      (T.erase 0).card_erase_add_one h1_in_U

    have hV_pos : 0 < ((T.erase 0).erase 1).card := by
      -- from `2 ≤ (T.erase 0).card` and `hV` we get `2 ≤ ((T.erase 0).erase 1).card + 1`
      have h2 : 2 ≤ ((T.erase 0).erase 1).card + 1 := by
        simpa [hV] using hU_ge2
      -- strip one `succ` on both sides: `1 ≤ ((T.erase 0).erase 1).card`
      have hge1 : 1 ≤ ((T.erase 0).erase 1).card :=
        (Nat.succ_le_succ_iff).mp (by simpa using h2)
      -- then `0 < …` via `Nat.succ_le.mp`
      exact Nat.succ_le.mp hge1
    -- Pick p from that remainder; p ≠ 0 and p ≠ 1 and p ∈ T.
    obtain ⟨p, hpV⟩ := Finset.card_pos.mp hV_pos
    have hpU  : p ∈ T.erase 0 := (Finset.mem_erase.mp hpV).2
    have hpT  : p ∈ T := (Finset.mem_erase.mp hpU).2
    have hp_ne1 : p ≠ 1 := (Finset.mem_erase.mp hpV).1
    have hp_ne0 : p ≠ 0 := (Finset.mem_erase.mp hpU).1
    refine ⟨p, ?_, hp_ne0, hp_ne1⟩
      -- turn `p ∈ T` into `p ∈ (↑T : Set _)`, then rewrite via `hTset`
    · have hpT_set : p ∈ (↑T : Set (ZMod v)) := by
        simpa using hpT            -- uses `Finset.mem_coe`
      simpa [hTset] using hpT_set  -- now `p ∈ pdsLine B v ℓ`


/-- If a PDS has `|B| = q+1 ≥ 3`, then **for any two distinct points** `p₁ ≠ p₂`
there is a line through them that contains a third point different from both. -/
lemma exists_third_point_on_line_with_two_points
  {B : Set ℤ} {v q : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v)
  (hfin : B.Finite) (hcard : B.ncard = q + 1) (hq3 : 3 ≤ q + 1)
  {p₁ p₂ : ZMod v} (hneq : p₁ ≠ p₂) :
  ∃ ℓ p, p ∈ pdsLine B v ℓ ∧
          p₁ ∈ pdsLine B v ℓ ∧
          p₂ ∈ pdsLine B v ℓ ∧
          p ≠ p₁ ∧ p ≠ p₂ := by
  classical
  -- Pick a line through p₁ and p₂.
  obtain ⟨ℓ, hp1ℓ, hp2ℓ⟩ :=
    exists_pdsLine_through_two_points (B := B) (v := v) h hneq

  -- The line is finite (image of a finite set).
  have hfinL : (pdsLine B v ℓ).Finite := by
    have : pdsLine B v ℓ = (fun b : ℤ => (b : ZMod v) + ℓ) '' B := by
      ext y; constructor
      · rintro ⟨b, hbB, rfl⟩; exact ⟨b, hbB, rfl⟩
      · rintro ⟨b, hbB, rfl⟩; exact ⟨b, hbB, rfl⟩
    simpa [this] using hfin.image (fun b : ℤ => (b : ZMod v) + ℓ)

  -- Work with the finset of the line.
  let T : Finset (ZMod v) := hfinL.toFinset
  have hTset : (↑T : Set (ZMod v)) = pdsLine B v ℓ := hfinL.coe_toFinset

  -- Card of the line is q+1.
  have hTcard : T.card = q + 1 := by
    have hline : (pdsLine B v ℓ).ncard = q + 1 :=
      ncard_pdsLine_of_card (B := B) (v := v) (q := q) h hfin hcard ℓ
    have : ((↑T : Set (ZMod v))).ncard = q + 1 := by
      simpa [hTset] using hline
    simpa [Set.ncard_eq_toFinset_card] using this

  -- p₁,p₂ are in that finset.
  have hp1T : p₁ ∈ T := by
    have : p₁ ∈ (↑T : Set (ZMod v)) := by simpa [hTset] using hp1ℓ
    simpa using this
  have hp2T : p₂ ∈ T := by
    have : p₂ ∈ (↑T : Set (ZMod v)) := by simpa [hTset] using hp2ℓ
    simpa using this

  -- From `hTcard` and `hq3` we get `3 ≤ T.card`.
  have hT_ge3 : 3 ≤ T.card := by simpa [hTcard] using hq3

  -- Erase p₁: still at least 2 elements.
  have hU : (T.erase p₁).card + 1 = T.card := T.card_erase_add_one hp1T
  have hU_ge2 : 2 ≤ (T.erase p₁).card := by
    have : 3 ≤ (T.erase p₁).card + 1 := by simpa [hU] using hT_ge3
    exact (Nat.succ_le_succ_iff).mp this

  -- p₂ is still in `T.erase p₁` (since `p₂ ≠ p₁`).
  have hp2_ne_p1 : p₂ ≠ p₁ := fun h => hneq h.symm
  have hp2_in_U : p₂ ∈ T.erase p₁ := by
    simp [Finset.mem_erase, hp2_ne_p1, hp2T]

  -- Erase p₂ as well: now at least one element remains.
  have hV : ((T.erase p₁).erase p₂).card + 1 = (T.erase p₁).card :=
    (T.erase p₁).card_erase_add_one hp2_in_U
  have hV_pos : 0 < ((T.erase p₁).erase p₂).card := by
    -- From `2 ≤ (T.erase p₁).card` and `hV`, get `1 ≤ ((T.erase p₁).erase p₂).card`
    have h2 : 2 ≤ ((T.erase p₁).erase p₂).card + 1 := by
      simpa [hV] using hU_ge2
    have hge1 : 1 ≤ ((T.erase p₁).erase p₂).card :=
      (Nat.succ_le_succ_iff).mp (by simpa using h2)
    exact Nat.succ_le.mp hge1

  -- Pick a third point p in the remainder; it’s ≠ p₁, ≠ p₂, and lies in the line.
  obtain ⟨p, hpV⟩ := Finset.card_pos.mp hV_pos
  have hpU  : p ∈ T.erase p₁ := (Finset.mem_erase.mp hpV).2
  have hpT  : p ∈ T := (Finset.mem_erase.mp hpU).2
  have hp_ne2 : p ≠ p₂ := (Finset.mem_erase.mp hpV).1
  have hp_ne1 : p ≠ p₁ := (Finset.mem_erase.mp hpU).1
  -- convert back to set-membership on the line
  have hpT_set : p ∈ (↑T : Set (ZMod v)) := by simpa using hpT
  have hpLine  : p ∈ pdsLine B v ℓ := by simpa [hTset] using hpT_set

  exact ⟨ℓ, p, hpLine, hp1ℓ, hp2ℓ, hp_ne1, hp_ne2⟩

/-- If `0 ≤ a < b < v` (naturals), then `a % v ≠ b % v`. -/
lemma mod_ne_of_lt_chain {a b v : ℕ}
    --(h0a : 0 ≤ a)
    (hab : a < b) (hbv : b < v) :
    a % v ≠ b % v := by
  -- From `a < b < v` we also have `a < v`
  have hav : a < v := lt_trans hab hbv
  -- Reduce both remainders since they are already below `v`
  have hmod_a : a % v = a := Nat.mod_eq_of_lt hav
  have hmod_b : b % v = b := Nat.mod_eq_of_lt hbv
  intro h
  -- If remainders were equal, the numbers would be equal
  have : a = b := by simpa [hmod_a, hmod_b] using h
  exact (ne_of_lt hab) this

/-- If `a < b` and `b < v`, then `(a : ZMod v) ≠ (b : ZMod v)`. -/
lemma zmod_coe_ne_of_lt_chain {a b v : ℕ} [NeZero v]
    (hab : a < b) (hbv : b < v) :
    (a : ZMod v) ≠ (b : ZMod v) := by
  -- From the chain we also have `a < v`
  have hav : a < v := lt_trans hab hbv
  -- If the casts were equal in `ZMod v`, their `val`s (remainders) would be equal.
  intro h
  have hval : (ZMod.val (a : ZMod v)) = ZMod.val (b : ZMod v) :=
    congrArg ZMod.val h
  -- But `ZMod.val` of a natural cast is exactly the remainder modulo `v`.
  -- With `a,b < v`, those remainders are just `a` and `b`.
  have : a % v = b % v := by
    -- these are standard simp lemmas:
    -- `ZMod.natCast_self`-style simp for `val` of a nat into `ZMod`,
    -- and `Nat.mod_eq_of_lt` because `a,b < v`.
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hav, Nat.mod_eq_of_lt hbv] using hval
  -- Contradict the modular inequality you already have.
  exact (mod_ne_of_lt_chain hab hbv) this

/-- If `v ≥ 3`, then `0` and `1` are distinct in `ZMod v`. -/
lemma zero_ne_one_zmod_of_three_le {v : ℕ} (hv : 3 ≤ v) :
    (0 : ZMod v) ≠ (1 : ZMod v) := by
  -- `1 < v` follows from `3 ≤ v`
  haveI : Fact (1 < v) := ⟨lt_of_lt_of_le (by decide : 1 < 3) hv⟩
  -- In a nontrivial type like `ZMod v` (when `1 < v`), we have `1 ≠ 0`
  -- and hence `0 ≠ 1`.
  simp

/-- If `v ≥ 3`, then `(1 : ZMod v) ≠ 2`. -/
lemma one_ne_two_zmod_of_three_le {v : ℕ} (hv : 3 ≤ v) :
    (1 : ZMod v) ≠ (2 : ZMod v) := by
  -- make `ZMod v` nontrivial
  haveI : Fact (1 < v) := ⟨lt_of_lt_of_le (by decide : 1 < 3) hv⟩
  -- we’ll contradict `0 ≠ 1`
  have h01 : (0 : ZMod v) ≠ (1 : ZMod v) := by simp
  -- assume `1 = 2`, subtract `1` on both sides to get `0 = 1`
  intro h12
  have h' := congrArg (fun z : ZMod v => z - (1 : ZMod v)) h12
  -- `h' : (1 - 1) = (2 - 1)`
  have h'' : (0 : ZMod v) = ((2 : ZMod v) - 1) := by
    simpa [sub_eq_add_neg] using h'
  -- compute `(2 : ZMod v) - 1 = 1`
  have h2sub1 : (2 : ZMod v) - 1 = (1 : ZMod v) := by
    norm_num
  -- contradiction: `0 = 1`
  exact h01 (by simp [h2sub1] at h'')

/-- If `v ≥ 3`, then `(0 : ZMod v) ≠ (2 : ZMod v)`. -/
lemma zero_ne_two_zmod_of_three_le {v : ℕ} (hv : 3 ≤ v) :
    (0 : ZMod v) ≠ (2 : ZMod v) := by
  intro h
  -- First rewrite the equality so it matches `ZMod.natCast_eq_natCast_iff`.
  have h' : ((0 : ℕ) : ZMod v) = (2 : ℕ) := by simpa using h
  -- Equality of casts ↔ congruence mod `v`
  have hmod : 0 ≡ 2 [MOD v] := (ZMod.natCast_eq_natCast_iff 0 2 v).1 h'
  -- From `0 ≡ 2 [MOD v]` we get `2 % v = 0`, hence `v ∣ 2`.
  have hv_mod : 2 % v = 0 := by
    -- `Nat.ModEq v a b` is definitionally `a % v = b % v`
    simpa [Nat.ModEq, Nat.zero_mod] using hmod.symm
  have hv_dvd2 : v ∣ 2 := Nat.dvd_of_mod_eq_zero hv_mod
  -- But `v ≥ 3` makes that impossible.
  have : 3 ≤ 2 := le_trans hv (Nat.le_of_dvd (by decide : 0 < 2) hv_dvd2)
  exact (Nat.not_succ_le_self 2) this

/-- Build the configuration with lines `ℓ01, ℓ02, ℓ12`, a third point `p` on `ℓ01`,
then a line `ℓ2p` through `2` and `p`, and a third point `q` on `ℓ2p`. -/
lemma exists_config_012_p_q
  {B : Set ℤ} {v q : ℕ} [NeZero v]
  (hv : 3 ≤ v)
  (h : IsPerfectDifferenceSetModulo B v)
  (hfin : B.Finite) (hcard : B.ncard = q + 1) (hq3 : 3 ≤ q + 1) :
  ∃ ℓ01 ℓ02 ℓ12 ℓ2p p q : ZMod v,
      (0 : ZMod v) ∈ pdsLine B v ℓ01 ∧ (1 : ZMod v) ∈ pdsLine B v ℓ01 ∧
      (0 : ZMod v) ∈ pdsLine B v ℓ02 ∧ (2 : ZMod v) ∈ pdsLine B v ℓ02 ∧
      (1 : ZMod v) ∈ pdsLine B v ℓ12 ∧ (2 : ZMod v) ∈ pdsLine B v ℓ12 ∧
      p ∈ pdsLine B v ℓ01 ∧ p ≠ 0 ∧ p ≠ 1 ∧
      (2 : ZMod v) ∈ pdsLine B v ℓ2p ∧ p ∈ pdsLine B v ℓ2p ∧
      q ∈ pdsLine B v ℓ2p ∧ q ≠ (2 : ZMod v) ∧ q ≠ p := by
  classical
  -- Pairwise distinctness of 0,1,2 from `v ≥ 3`
  have h01 : (0 : ZMod v) ≠ (1 : ZMod v) := zero_ne_one_zmod_of_three_le hv
  have h02 : (0 : ZMod v) ≠ (2 : ZMod v) := zero_ne_two_zmod_of_three_le hv
  have h12 : (1 : ZMod v) ≠ (2 : ZMod v) := one_ne_two_zmod_of_three_le hv

  -- Lines through the pairs (0,1), (0,2), (1,2)
  obtain ⟨ℓ01, h0ℓ01, h1ℓ01⟩ :=
    exists_pdsLine_through_two_points (B := B) (v := v) h (x₁ := (0 : ZMod v)) (x₂ := 1) h01
  obtain ⟨ℓ02, h0ℓ02, h2ℓ02⟩ :=
    exists_pdsLine_through_two_points (B := B) (v := v) h (x₁ := (0 : ZMod v)) (x₂ := 2) h02
  obtain ⟨ℓ12, h1ℓ12, h2ℓ12⟩ :=
    exists_pdsLine_through_two_points (B := B) (v := v) h (x₁ := (1 : ZMod v)) (x₂ := 2) h12

  -- A third point `p` on ℓ01, different from 0 and 1
  obtain ⟨p, hpℓ01, hp0, hp1⟩ :=
    exists_third_point_on_line_with_0_1
      (B := B) (v := v) (q := q) h hfin hcard hq3 h0ℓ01 h1ℓ01

  -- Show `p ≠ 2` using "no 0,1,2 on the same line"
  have h2_not_on_ℓ01 : (2 : ZMod v) ∉ pdsLine B v ℓ01 := by
    have hNo := not012_on_same_pdsLine (B := B) (v := v) h hv ℓ01
    exact fun h2 => (hNo ⟨h0ℓ01, h1ℓ01, h2⟩).elim
  have hp2 : p ≠ (2 : ZMod v) := by
    intro hpeq
    have : (2 : ZMod v) ∈ pdsLine B v ℓ01 := by simpa [hpeq] using hpℓ01
    exact h2_not_on_ℓ01 this

  -- The line through {2,p}
  obtain ⟨ℓ2p, h2ℓ2p, hpℓ2p⟩ :=
    exists_pdsLine_through_two_points (B := B) (v := v) h (x₁ := (2 : ZMod v)) (x₂ := p) (by
      exact ne_comm.mp hp2)

  -- On that line, get a third point `q ≠ 2,p`.
  obtain ⟨ℓ', q, hqℓ', h2ℓ', hpℓ', hq2, hqp⟩ :=
    exists_third_point_on_line_with_two_points
      (B := B) (v := v) (q := q) h hfin hcard hq3
      (p₁ := (2 : ZMod v)) (p₂ := p) (by exact ne_comm.mp hp2)

  -- Uniqueness: `ℓ' = ℓ2p`, so `q ∈ pdsLine B v ℓ2p`.
  have : ℓ' = ℓ2p := by
    have hcollapse :=
      pds_points_lines_collapse (B := B) (v := v) h
        (p₁ := (2 : ZMod v)) (p₂ := p) (l₁ := ℓ') (l₂ := ℓ2p)
        h2ℓ' hpℓ' h2ℓ2p hpℓ2p
    rcases hcollapse with hEq | hEq
    · exact (hp2 (by simpa using hEq.symm)).elim
    · exact hEq
  have hqℓ2p : q ∈ pdsLine B v ℓ2p := by simpa [this] using hqℓ'

  -- Package everything
  exact ⟨ℓ01, ℓ02, ℓ12, ℓ2p, p, q,
    h0ℓ01, h1ℓ01, h0ℓ02, h2ℓ02, h1ℓ12, h2ℓ12,
    hpℓ01, hp0, hp1,
    h2ℓ2p, hpℓ2p,
    hqℓ2p, hq2, hqp⟩

/-- Using the configuration, produce
`p₁ = q`, `p₂ = 1`, `p₃ = p` and `l₁ = ℓ02`, `l₂ = ℓ01`, `l₃ = ℓ12`
with the required incidences. -/
lemma exists_pattern_from_config
  {B : Set ℤ} {v q : ℕ} [NeZero v]
  (hv : 3 ≤ v)
  (h : IsPerfectDifferenceSetModulo B v)
  (hf : B.Finite) (hcard : B.ncard = q + 1) (hq3 : 3 ≤ q + 1) :
  ∃ (p₁ p₂ p₃ : ZMod v) (l₁ l₂ l₃ : ZMod v),
    p₁ ∉ pdsLine B v l₂ ∧ p₁ ∉ pdsLine B v l₃ ∧
    p₂ ∉ pdsLine B v l₁ ∧ p₂ ∈ pdsLine B v l₂ ∧ p₂ ∈ pdsLine B v l₃ ∧
    p₃ ∉ pdsLine B v l₁ ∧ p₃ ∈ pdsLine B v l₂ ∧ p₃ ∉ pdsLine B v l₃ := by
  classical
  rcases exists_config_012_p_q (B := B) (v := v) (q := q) hv h hf hcard hq3 with
    ⟨ℓ01, ℓ02, ℓ12, ℓ2p, p, q, h0ℓ01, h1ℓ01, h0ℓ02, h2ℓ02, h1ℓ12, h2ℓ12,
      hpℓ01, hp0, hp1, h2ℓ2p, hpℓ2p, hqℓ2p, hq2, hqp⟩
  -- We target the assignment:
  --   p₁ := q,  p₂ := 1,  p₃ := p,
  --   l₁ := ℓ02, l₂ := ℓ01, l₃ := ℓ12.
  refine ⟨q, (1 : ZMod v), p, ℓ02, ℓ01, ℓ12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- p₁ ∉ l₂ :  q ∉ ℓ01
    -- If `q ∈ ℓ01`, collapsing on the pair `{p,q}` forces `ℓ01 = ℓ2p`,
    -- hence `2 ∈ ℓ01`, contradicting `not012_on_same_pdsLine`.
    intro hqℓ01
    -- collapse for points p,q on lines ℓ01 and ℓ2p
    have hcollapse :=
      pds_points_lines_collapse (B := B) (v := v) h
        (p₁ := p) (p₂ := q) (l₁ := ℓ01) (l₂ := ℓ2p)
        hpℓ01 hqℓ01 hpℓ2p hqℓ2p
    -- from the collapse, the `p = q` branch contradicts `hqp`, so we get `ℓ01 = ℓ2p`
    have hℓeq : ℓ01 = ℓ2p := by
      rcases hcollapse with hpeq | hleq
      · exact (False.elim (hqp hpeq.symm))
      · exact hleq
    -- therefore 2 ∈ ℓ01
    have h2ℓ01 : (2 : ZMod v) ∈ pdsLine B v ℓ01 := by
      simpa [hℓeq] using h2ℓ2p
    -- contradict the "no 0,1,2 on the same line" lemma
    have hNo := not012_on_same_pdsLine (B := B) (v := v) h hv ℓ01
    exact (hNo ⟨h0ℓ01, h1ℓ01, h2ℓ01⟩).elim
  · -- p₁ ∉ l₃ :  q ∉ ℓ12
    -- If `q ∈ ℓ12`, collapse on `{2,q}` across `ℓ12` and `ℓ2p` to get `ℓ12 = ℓ2p`
    -- (since `q ≠ 2`). Then `1 ∈ ℓ2p`; collapsing `{1,p}` across `ℓ01` and `ℓ2p`
    -- forces `ℓ01 = ℓ2p` (since `p ≠ 1`), hence `2 ∈ ℓ01`, contradicting `not012_on_same_pdsLine`.
    intro hqℓ12
    have hcollapse :=
      pds_points_lines_collapse (B := B) (v := v) h
        (p₁ := (2 : ZMod v)) (p₂ := q) (l₁ := ℓ12) (l₂ := ℓ2p)
        h2ℓ12 hqℓ12 h2ℓ2p hqℓ2p
    have hℓeq : ℓ12 = ℓ2p := by
      rcases hcollapse with h2q | hlin
      · exact (hq2 h2q.symm).elim
      · exact hlin
    have h1ℓ2p : (1 : ZMod v) ∈ pdsLine B v ℓ2p := by
      simpa [hℓeq] using h1ℓ12

    -- Now collapse on `{1,p}` across `ℓ01` and `ℓ2p`.
    have hcollapse' :=
      pds_points_lines_collapse (B := B) (v := v) h
        (p₁ := (1 : ZMod v)) (p₂ := p) (l₁ := ℓ01) (l₂ := ℓ2p)
        h1ℓ01 hpℓ01 h1ℓ2p hpℓ2p
    have hℓ01eqℓ2p : ℓ01 = ℓ2p := by
      rcases hcollapse' with h1p | hlin
      · exact (hp1 h1p.symm).elim
      · exact hlin

    -- Then `2 ∈ ℓ01`, contradicting `not012_on_same_pdsLine` for `ℓ01`.
    have h2ℓ01 : (2 : ZMod v) ∈ pdsLine B v ℓ01 := by
      simpa [hℓ01eqℓ2p] using h2ℓ2p
    have hNo := not012_on_same_pdsLine (B := B) (v := v) h hv ℓ01
    exact (hNo ⟨h0ℓ01, h1ℓ01, h2ℓ01⟩).elim
  · -- p₂ ∉ l₁ :  1 ∉ ℓ02   (follows from `not012_on_same_pdsLine`)
    -- The line `ℓ02` already contains `0` and `2`, so it cannot contain `1`.
    have hNo := not012_on_same_pdsLine (B := B) (v := v) h hv ℓ02
    exact fun h1 => (hNo ⟨h0ℓ02, h1, h2ℓ02⟩).elim
  · -- p₂ ∈ l₂ :  1 ∈ ℓ01
    exact h1ℓ01
  · -- p₂ ∈ l₃ :  1 ∈ ℓ12
    exact h1ℓ12
  · -- p₃ ∉ l₁ :  p ∉ ℓ02
    -- If `p ∈ ℓ02`, then `{0,p}` lies on both `ℓ01` and `ℓ02`,
    -- so collapse gives `ℓ01 = ℓ02` (since `p ≠ 0`), hence `1 ∈ ℓ02`,
    -- contradicting `not012_on_same_pdsLine` on `ℓ02`.
    intro hpℓ02
    have hcollapse :=
      pds_points_lines_collapse (B := B) (v := v) h
        (p₁ := (0 : ZMod v)) (p₂ := p) (l₁ := ℓ01) (l₂ := ℓ02)
        h0ℓ01 hpℓ01 h0ℓ02 hpℓ02
    have hℓ01eqℓ02 : ℓ01 = ℓ02 := by
      rcases hcollapse with h0p | hleq
      · exact (hp0 h0p.symm).elim
      · exact hleq
    -- then `1 ∈ ℓ02`
    have h1ℓ02 : (1 : ZMod v) ∈ pdsLine B v ℓ02 := by
      simpa [hℓ01eqℓ02] using h1ℓ01
    -- contradiction with "no 0,1,2 on the same line" for `ℓ02`
    have hNo := not012_on_same_pdsLine (B := B) (v := v) h hv ℓ02
    exact (hNo ⟨h0ℓ02, h1ℓ02, h2ℓ02⟩).elim
  · -- p₃ ∈ l₂ :  p ∈ ℓ01
    exact hpℓ01
  · -- p₃ ∉ l₃ :  p ∉ ℓ12
    -- If `p ∈ ℓ12`, then `{1,p}` lies on both `ℓ01` and `ℓ12`,
    -- so collapse gives `ℓ01 = ℓ12` (since `p ≠ 1`), hence `0 ∈ ℓ12`,
    -- and with `1,2 ∈ ℓ12` we contradict `not012_on_same_pdsLine`.
    intro hpℓ12
    have hcollapse :=
      pds_points_lines_collapse (B := B) (v := v) h
        (p₁ := (1 : ZMod v)) (p₂ := p) (l₁ := ℓ01) (l₂ := ℓ12)
        h1ℓ01 hpℓ01 h1ℓ12 hpℓ12
    have hℓ01eqℓ12 : ℓ01 = ℓ12 := by
      rcases hcollapse with h1p | hleq
      · exact (hp1 h1p.symm).elim
      · exact hleq
    -- then `0 ∈ ℓ12`
    have h0ℓ12 : (0 : ZMod v) ∈ pdsLine B v ℓ12 := by
      simpa [hℓ01eqℓ12] using h0ℓ01
    -- contradiction with "no 0,1,2 on the same line" for `ℓ12`
    have hNo := not012_on_same_pdsLine (B := B) (v := v) h hv ℓ12
    exact (hNo ⟨h0ℓ12, h1ℓ12, h2ℓ12⟩).elim

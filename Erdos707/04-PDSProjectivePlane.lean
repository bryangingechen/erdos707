import Mathlib.Combinatorics.Configuration
import Erdos707.«03-PDSPointsLines»

/-- From a perfect difference set `B` with `|B| = q+1 ≥ 3` (hence `v = q^2+q+1 ≥ 7`),
we get a projective-plane structure on points/lines both `ZMod v`, with incidence
given by `pdsMembership B v`. -/
noncomputable def pdsProjectivePlane
  {B : Set ℤ} {v q : ℕ} [NeZero v]
  (hv : 3 ≤ v)
  (hPDS : IsPerfectDifferenceSetModulo B v)
  (hfin : B.Finite) (hcard : B.ncard = q + 1) (hq3 : 3 ≤ q + 1) :
  @Configuration.ProjectivePlane (ZMod v) (ZMod v) (pdsMembershipFlipped B v) := by
  classical
  -- Use our PDS incidence as the `Membership` instance.
  letI : Membership (ZMod v) (ZMod v) := pdsMembershipFlipped B v
  refine
    { ----------------------------------------------------------------
      -- Nondegenerate
      ----------------------------------------------------------------
      exists_point := ?_,
      exists_line := ?_,
      eq_or_eq := ?_,
      ----------------------------------------------------------------
      -- HasPoints
      ----------------------------------------------------------------
      mkPoint := ?_,
      mkPoint_ax := ?_,
      ----------------------------------------------------------------
      -- HasLines
      ----------------------------------------------------------------
      mkLine := ?_,
      mkLine_ax := ?_,
      ----------------------------------------------------------------
      -- ProjectivePlane extra axiom: 3 points/3 lines in general position
      ----------------------------------------------------------------
      exists_config := ?_ }

  -- (1) For every line ℓ, there is a point not on ℓ.
  · -- uses your `exists_point_not_on_pdsLine`
    intro ℓ
    obtain ⟨p, hp⟩ := exists_point_not_on_pdsLine (B := B) (v := v) hPDS hv ℓ
    exact ⟨p, by simpa [pdsMembership] using hp⟩

  -- (2) For every point p, there is a line not through p.
  · -- uses your `exists_line_not_through_point`
    intro p
    obtain ⟨ℓ, hℓ⟩ := exists_line_not_through_point (B := B) (v := v) hPDS hv p
    exact ⟨ℓ, by simpa [pdsMembership] using hℓ⟩

  -- (3) If two points lie on two lines, either the points coincide or the lines do.
  · -- uses your `pds_points_lines_collapse`
    intro p₁ p₂ ℓ₁ ℓ₂ hp1l1 hp2l1 hp1l2 hp2l2
    have hp1l1' : p₁ ∈ pdsLine B v ℓ₁ := by simpa [pdsMembership] using hp1l1
    have hp2l1' : p₂ ∈ pdsLine B v ℓ₁ := by simpa [pdsMembership] using hp2l1
    have hp1l2' : p₁ ∈ pdsLine B v ℓ₂ := by simpa [pdsMembership] using hp1l2
    have hp2l2' : p₂ ∈ pdsLine B v ℓ₂ := by simpa [pdsMembership] using hp2l2
    exact pds_points_lines_collapse (B := B) (v := v) hPDS hp1l1' hp2l1' hp1l2' hp2l2'

  -- (4) For distinct lines, provide an intersection point.
  · -- `mkPoint`
    intro l₁ l₂ hneq
    exact pdsCommonPoint (B := B) (v := v) hPDS l₁ l₂ hneq

  -- (5) Show that `mkPoint` lies on both lines.
  · -- `mkPoint_ax`
    intro l₁ l₂ hneq
    -- your lemma returns both incidences directly
    have hboth :=
      pdsCommonPoint_mem_both (B := B) (v := v) hPDS (x₁ := l₁) (x₂ := l₂) hneq
    simpa [pdsMembership] using hboth

  -- (6) For distinct points, provide the line through them.
  · -- `mkLine`
    intro p₁ p₂ hneq
    exact pdsCommonLine (B := B) (v := v) hPDS p₁ p₂ hneq

  -- (7) Show that both points lie on `mkLine`.
  · -- `mkLine_ax`
    intro p₁ p₂ hneq
    have hboth :=
      pdsCommonLine_mem_both (B := B) (v := v) hPDS (x₁ := p₁) (x₂ := p₂) hneq
    simpa [pdsMembership] using hboth

  -- (8) Provide the 3-points/3-lines configuration in general position.
  · -- uses your `exists_pattern_from_config`
    rcases
      exists_pattern_from_config (B := B) (v := v) (q := q)
        hv hPDS hfin hcard hq3
      with
      ⟨p₁, p₂, p₃, l₁, l₂, l₃,
        h₁₂, h₁₃, h₂₁, h₂₂, h₂₃, h₃₁, h₃₂, h₃₃⟩
    refine ⟨p₁, p₂, p₃, l₁, l₂, l₃,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simpa [pdsMembership]  -- rewrite incidences back to `pdsLine`-form
      using (by assumption)

/-- `x` lies on the line `y` iff `-y` lies on the line `-x`. -/
lemma mem_pdsLine_neg_swap
    (B : Set ℤ) (v : ℕ) (x y : ZMod v) :
    x ∈ pdsLine B v y ↔ (-y) ∈ pdsLine B v (-x) := by
  classical
  constructor
  · -- `x ∈ line y  ⇒  -y ∈ line (-x)`
    intro hx
    rcases (mem_pdsLine_iff_sub_coe_mem B v x y).1 hx with ⟨b, hbB, hxy⟩
    -- use `x - y = (-y) - (-x)` to flip
    have : ((-y : ZMod v) - (-x)) = (b : ZMod v) := by
      -- rewrite `(x - y)` in `hxy` to `(-y) - (-x)`
      have hswap : (x - y : ZMod v) = (-y) - (-x) := by
        simp [sub_eq_add_neg, add_comm]   -- `x - y = (-y) - (-x)`
      simpa [hswap] using hxy
    exact (mem_pdsLine_iff_sub_coe_mem B v (-y) (-x)).2 ⟨b, hbB, this⟩
  · -- `-y ∈ line (-x)  ⇒  x ∈ line y`
    intro hneg
    rcases (mem_pdsLine_iff_sub_coe_mem B v (-y) (-x)).1 hneg with ⟨b, hbB, hnegEq⟩
    -- flip back using the same identity
    have : (x - y : ZMod v) = (b : ZMod v) := by
      have hswap : (x - y : ZMod v) = (-y) - (-x) := by
        simp [sub_eq_add_neg, add_comm]
      simpa [hswap] using hnegEq
    exact (mem_pdsLine_iff_sub_coe_mem B v x y).2 ⟨b, hbB, this⟩

/-- Packed as a `Polarity`: data and incidence preservation. -/
structure Polarity (P L : Type*) [Membership P L] [Configuration.ProjectivePlane P L] : Type _ where
  φ : P ≃ L
  preserves_incidence :
    ∀ (p : P) (ℓ : L), (p ∈ ℓ) ↔ (φ.symm ℓ ∈ φ p)

/-- Absolute points of a polarity. -/
def polarity_absolutePoints
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    (C : Polarity P L) : Set P :=
  {p | p ∈ C.φ p}

def polarity_absoluteLines
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    (C : Polarity P L) : Set L :=
  {ℓ | C.φ.symm ℓ ∈ ℓ}

/-- The “negation” map `x ↦ -x` on `ZMod v` defines a polarity for the PDS geometry:
points go to lines by `x ↦ -x`, and incidence is preserved:
`x ∈ ℓ ↔ (-ℓ) ∈ (-x)` (i.e. `x` lies on line `ℓ` iff the image of `ℓ` lies on the image of `x`). -/
noncomputable def pdsNegPolarity
  {B : Set ℤ} {v q : ℕ} [NeZero v]
  (hv : 3 ≤ v)
  (hPDS : IsPerfectDifferenceSetModulo B v)
  (hfin : B.Finite) (hcard : B.ncard = q + 1) (hq3 : 3 ≤ q + 1) :
  @Polarity (ZMod v) (ZMod v)
    (pdsMembershipFlipped B v)
    (pdsProjectivePlane (B := B) (v := v) (q := q) hv hPDS hfin hcard hq3)
:= by
  classical
  -- Use our incidence for `∈`.
  letI : Membership (ZMod v) (ZMod v) := pdsMembershipFlipped B v
  -- And the PDS projective plane structure you constructed earlier.
  letI := pdsProjectivePlane (B := B) (v := v) (q := q) hv hPDS hfin hcard hq3
  refine
  { φ :=
      { toFun := fun x : ZMod v => -x
        invFun := fun ℓ : ZMod v => -ℓ
        left_inv := by intro x; simp
        right_inv := by intro ℓ; simp },
    preserves_incidence := ?pres }
  -- Incidence preservation is exactly your “neg-swap” lemma:
  -- `x ∈ ℓ ↔ (-ℓ) ∈ (-x)`.
  · intro x ℓ
    -- i.e. `x ∈ pdsLine B v ℓ ↔ (-ℓ) ∈ pdsLine B v (-x)`
    -- proved earlier as `mem_pdsLine_neg_swap`.
    -- (Provide the proof here; keeping it `sorry` per your request.)
    simpa using (mem_pdsLine_neg_swap (B := B) (v := v) x ℓ)

/-- A point `x` lies on the line `-x` iff its “double” is the residue of some `b ∈ B`. -/
lemma mem_negLine_iff_exists_coe_eq_double
    (B : Set ℤ) (v : ℕ) (x : ZMod v) :
    x ∈ pdsLine B v (-x) ↔ ∃ b ∈ B, (b : ZMod v) = x + x := by
  classical
  constructor
  · -- `→`
    intro hx
    rcases (mem_pdsLine_iff_sub_coe_mem B v x (-x)).1 hx with ⟨b, hbB, h⟩
    -- `h : x - (-x) = (b : ZMod v)` and `x - (-x) = x + x`
    have hxsub : (x - (-x) : ZMod v) = x + x := by
      simp [sub_eq_add_neg]
    refine ⟨b, hbB, ?_⟩
    -- Flip sides to match the requested orientation `(b : ZMod v) = x + x`
    simpa [hxsub] using h.symm
  · -- `←`
    intro h
    rcases h with ⟨b, hbB, hbEq⟩
    -- Want `(x - (-x)) = (b : ZMod v)`
    have hxsub : (x - (-x) : ZMod v) = x + x := by
      simp [sub_eq_add_neg]
    have : (x - (-x) : ZMod v) = (b : ZMod v) := by
      simpa [hxsub] using hbEq.symm
    exact (mem_pdsLine_iff_sub_coe_mem B v x (-x)).2 ⟨b, hbB, this⟩

/-- If `v % 2 = 1`, then for every `b : ZMod v` there is a unique `x` with `x + x = b`. -/
lemma existsUnique_double_eq_of_mod_two_eq_one
  {v : ℕ} (hv : v % 2 = 1) (b : ZMod v) :
  ∃! x : ZMod v, x + x = b := by
  classical
  -- gcd(2,v)=1 from hv
  have hodd : Odd v := Nat.odd_iff.mpr hv
  have hcop_v2 : Nat.Coprime v 2 := (Nat.coprime_two_right).mpr hodd
  have hgcd : Nat.gcd 2 v = 1 := by
    simpa [Nat.coprime_iff_gcd_eq_one] using hcop_v2.symm

  -- Bézout over ℤ:
  have bezout_int :
      (Nat.gcd 2 v : ℤ)
        = (2 : ℤ) * Nat.gcdA 2 v + (v : ℤ) * Nat.gcdB 2 v :=
    (Nat.gcd_eq_gcd_ab 2 v)

  -- Reduce mod v
  have bezout_zmod :
      (1 : ZMod v)
        = (2 : ZMod v) * (Nat.gcdA 2 v : ZMod v)
          + (0 : ZMod v) * (Nat.gcdB 2 v : ZMod v) := by
    have : ((Nat.gcd 2 v : ℤ) : ZMod v)
              = ((2 : ℤ) : ZMod v) * (Nat.gcdA 2 v : ℤ)
                + ((v : ℤ) : ZMod v) * (Nat.gcdB 2 v : ℤ) := by
      simpa using congrArg (fun z : ℤ => (z : ZMod v)) bezout_int
    have hv0 : ((v : ℤ) : ZMod v) = 0 := by
      simp
    simpa [hgcd, hv0, two_mul, Int.cast_ofNat, Int.cast_mul, Int.cast_add] using this

  -- Right inverse of 2 (before naming u)
  have two_right_inv :
      (2 : ZMod v) * (Nat.gcdA 2 v : ZMod v) = 1 := by
    simpa [zero_mul, add_comm] using bezout_zmod.symm

  -- Name u with the right type
  set u : ZMod v := ((Nat.gcdA 2 v : ℤ) : ZMod v) with hu
  -- Specialize the right-inverse to u
  have two_right_inv' : (2 : ZMod v) * u = 1 := by
    simpa [hu] using two_right_inv

  -- Existence: x := u * b
  refine ⟨u * b, ?hx, ?uniq⟩
  · have : ((2 : ZMod v) * u) * b = b := by simp [two_right_inv', one_mul]
    -- (2*u)*b = 2*(u*b); and 2*y = y + y in ZMod
    simpa [mul_left_comm, mul_assoc, two_mul, add_mul] using this

  -- Uniqueness: if y+y=b then (2)*y=b; multiply by u on the left, use 2*u=1.
  · intro y hy
    -- rewrite to (2 : ZMod v) * y = b
    have hy2 : (2 : ZMod v) * y = b := by
      simpa [two_mul] using hy
    -- left-multiply both sides by u
    have hmul : ((2 : ZMod v) * u) * y = u * b := by
      simpa [mul_left_comm, mul_assoc] using congrArg (fun t => u * t) hy2
    -- since (2*u) = 1, this reduces to y = u * b
    have hy_eq : y = u * b := by
      simpa [two_right_inv', one_mul] using hmul
    exact hy_eq

/-- If `v % 2 = 1`, then for any set `Bc : Set (ZMod v)`,
there is a bijection between `Bc` and the set of `x : ZMod v`
such that `x + x = b` for some `b ∈ Bc`. -/
noncomputable
def equiv_Bc_solutions_double_eq_of_mod_two_eq_one
    {v : ℕ} (hv : v % 2 = 1) (Bc : Set (ZMod v)) :
    { b : ZMod v // b ∈ Bc } ≃ { x : ZMod v // ∃ b ∈ Bc, x + x = b } :=
by
  classical
  refine
    { toFun := ?toFun
      , invFun := ?invFun
      , left_inv := ?left
      , right_inv := ?right } ;
  · -- forward map: `b ↦` the unique `x` with `x + x = b`
    intro bHb
    rcases bHb with ⟨b, hb⟩
    have hExU : ∃! x : ZMod v, x + x = b :=
      existsUnique_double_eq_of_mod_two_eq_one (v:=v) hv b
    let x := Classical.choose hExU.exists
    have hx : x + x = b := Classical.choose_spec hExU.exists
    exact ⟨x, ⟨b, hb, hx⟩⟩
  · -- inverse map: `⟨x, ∃ b ∈ Bc, x + x = b⟩ ↦ ⟨x + x, _⟩`
    intro xHx
    rcases xHx with ⟨x, hx⟩
    refine ⟨x + x, ?_⟩
    -- use the existential only to prove a `Prop`
    rcases hx with ⟨b, hb, hx⟩
    simpa [hx] using hb
  · -- left inverse: `b ↦ x ↦ (x + x)` equals `b`
    intro bHb
    rcases bHb with ⟨b, hb⟩
    -- unfold the forward map's choice for this `b`
    have hExU : ∃! x : ZMod v, x + x = b :=
      existsUnique_double_eq_of_mod_two_eq_one (v:=v) hv b
    let x := Classical.choose hExU.exists
    have hx : x + x = b := Classical.choose_spec hExU.exists
    -- the inverse sends that `x` to `x + x`, which is `b`
    apply Subtype.ext
    simp [x, hx]
  · -- right inverse: `x ↦ (x + x) ↦` the unique solution for `b = x + x` is `x`
    intro xHx
    rcases xHx with ⟨x, hx⟩
    -- set `b := x + x` and bring in uniqueness for that `b`
    let b : ZMod v := x + x
    have hExU : ∃! y : ZMod v, y + y = b :=
      existsUnique_double_eq_of_mod_two_eq_one (v:=v) hv b
    -- the forward map at `b` picks the unique `y` with `y + y = b`
    let y := Classical.choose hExU.exists
    have hy : y + y = b := Classical.choose_spec hExU.exists
    -- our original `x` also satisfies `x + x = b`
    have hx' : x + x = b := by simp [b]
    have : y = x := hExU.unique hy hx'
    -- conclude equality of subtypes
    apply Subtype.ext
    simp [y, this, b]

/-- Counting corollary: the number of `x` with `x + x = b` for some `b ∈ Bc`
equals `ncard Bc`. -/
lemma ncard_solutions_double_eq_of_mod_two_eq_one
    {v : ℕ} [NeZero v] (hv : v % 2 = 1) (Bc : Set (ZMod v)) :
    ({x : ZMod v | ∃ b ∈ Bc, x + x = b}.ncard) = Bc.ncard := by
  classical
  -- convert both `Set.ncard`s to `Nat.card` on the corresponding subtypes
  have hS :
      ({x : ZMod v | ∃ b ∈ Bc, x + x = b}.ncard)
        = Nat.card {x : ZMod v // ∃ b ∈ Bc, x + x = b} := by
    simpa using (Nat.card_coe_set_eq (s := {x : ZMod v | ∃ b ∈ Bc, x + x = b})).symm
  have hB :
      Bc.ncard = Nat.card {b : ZMod v // b ∈ Bc} := by
    simpa using (Nat.card_coe_set_eq (s := Bc)).symm
  -- the subtypes are finite (since `ZMod v` is finite), and we have an `Equiv` between them
  have hc :
      Nat.card {x : ZMod v // ∃ b ∈ Bc, x + x = b}
        = Nat.card {b : ZMod v // b ∈ Bc} := by
    -- `Finite.card_eq` ↔ `Nonempty (α ≃ β)`
    -- we need a witness that the *type* `{x // …} ≃ {b // …}` is inhabited
    have h :
      Nonempty ({x : ZMod v // ∃ b ∈ Bc, x + x = b} ≃ {b : ZMod v // b ∈ Bc}) :=
      ⟨(equiv_Bc_solutions_double_eq_of_mod_two_eq_one (v:=v) hv Bc).symm⟩
    simpa using (Finite.card_eq.mpr
      ⟨(equiv_Bc_solutions_double_eq_of_mod_two_eq_one (v:=v) hv Bc).symm⟩)
  -- finish
  exact (hS.trans hc).trans hB.symm

/-- The set of residues in `ZMod v` corresponding to a set `B ⊆ ℕ`. -/
def pdsResidues (B : Set ℤ) (v : ℕ) : Set (ZMod v) :=
  (fun b : ℤ => (b : ZMod v)) '' B

/-- The canonical map from elements of `B` to their residues in `ZMod v`,
viewed as a map between subtypes. -/
def coeToResidue (B : Set ℤ) (v : ℕ) :
    {b : ℤ // b ∈ B} → {c : ZMod v // c ∈ pdsResidues B v} :=
  fun b => ⟨(b.1 : ZMod v), ⟨b.1, b.2, rfl⟩⟩

/-- In a perfect difference set mod `v`, the map `b ↦ (b : ZMod v)` from `B`
to its residue image is bijective. -/
lemma bijective_coeToResidue_of_pds
    {B : Set ℤ} {v : ℕ} [NeZero v]
    (hPDS : IsPerfectDifferenceSetModulo B v) :
    Function.Bijective (coeToResidue B v) := by
  classical
  refine ⟨?inj, ?surj⟩
  · -- Injective: use `coe_injOn_of_pds`.
    intro b₁ b₂ h
    -- Pull back equality on subtypes to equality of underlying values in `ZMod v`.
    have hval : ((b₁.1 : ZMod v)) = (b₂.1 : ZMod v) := by
      simpa using congrArg Subtype.val h
    -- Injectivity of coercion on `B` from the PDS hypothesis.
    have hinj : Set.InjOn (fun b : ℤ => (b : ZMod v)) B :=
      coe_injOn_of_pds (v := v) hPDS
    -- Conclude equality in `ℤ`, then lift to the subtype.
    have : b₁.1 = b₂.1 := hinj b₁.2 b₂.2 hval
    exact Subtype.ext (by simpa using this)
  · -- Surjective: by definition of `pdsResidues` as the image.
    intro y
    rcases y with ⟨c, hc⟩
    rcases hc with ⟨b, hb, rfl⟩
    refine ⟨⟨b, hb⟩, rfl⟩

/-- If `B` is a perfect difference set mod `v`, then its residue set
`pdsResidues B v` has the same cardinality as `B`. -/
lemma ncard_pdsResidues_eq_ncard
    {B : Set ℤ} {v : ℕ} [NeZero v]
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite) :
    (pdsResidues B v).ncard = B.ncard := by
  classical
  -- finiteness of the residue image (image of a finite set)
  have hfinRes : (pdsResidues B v).Finite := by
    simpa [pdsResidues] using hfin.image (fun b : ℤ => (b : ZMod v))

  -- Fintype instances for the two subtypes `↥B` and `↥(pdsResidues B v)`
  letI := hfin.fintype
  letI := hfinRes.fintype

  -- Equivalence coming from the bijection `b ↦ (b : ZMod v)`
  let e :
      {b : ℤ // b ∈ B} ≃ {c : ZMod v // c ∈ pdsResidues B v} :=
    Equiv.ofBijective (coeToResidue B v)
      (bijective_coeToResidue_of_pds (v := v) hPDS)

  -- Bridge `ncard` to `Nat.card` on subtypes
  have h₁ :
      (pdsResidues B v).ncard = Nat.card {c : ZMod v // c ∈ pdsResidues B v} := by
    simpa using (Nat.card_coe_set_eq (s := pdsResidues B v)).symm
  have h₂ :
      B.ncard = Nat.card {b : ℤ // b ∈ B} := by
    simpa using (Nat.card_coe_set_eq (s := B)).symm

  -- Equal cardinalities via the equivalence
  have hc :
      Nat.card {c : ZMod v // c ∈ pdsResidues B v}
        = Nat.card {b : ℤ // b ∈ B} := by
    -- `Fintype.card_congr e` gives equality in the `Fintype.card` world
    simpa [Nat.card_eq_fintype_card] using (Fintype.card_congr e).symm

  exact (h₁.trans hc).trans h₂.symm

/-- In the PDS geometry from `B ⊆ ℕ` modulo `v`, the absolute points
of the **negation polarity** are exactly the set `{x | x ∈ pdsLine B v (-x)}`. -/
lemma polarity_absolutePoints_pdsNegPolarity_eq_negLine
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hv3 : 3 ≤ v)
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite) (hcard : B.ncard = q + 1) (hq3 : 3 ≤ q + 1) :
    @polarity_absolutePoints (ZMod v) (ZMod v)
      (pdsMembershipFlipped B v)
      (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
      (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
    =
    {x : ZMod v | x ∈ pdsLine B v (-x)} := rfl

/-- Membership form of `polarity_absolutePoints_pdsNegPolarity_eq_negLine`. -/
lemma mem_polarity_absolutePoints_pdsNegPolarity_iff
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hv3 : 3 ≤ v)
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite) (hcard : B.ncard = q + 1) (hq3 : 3 ≤ q + 1)
    (x : ZMod v) :
    x ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
      (pdsMembershipFlipped B v)
      (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
      (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
    ↔ x ∈ pdsLine B v (-x) := by
  -- This is just the pointwise version of the set equality above.
  -- You can later `simp` with it after proving the equality lemma.
  simp [polarity_absolutePoints_pdsNegPolarity_eq_negLine
           (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3]

/-- In the PDS geometry from `B ⊆ ℕ` modulo `v`, a point `x` is absolute for the
**negation polarity** iff its “double” equals the residue of some `b ∈ B`. -/
lemma mem_polarity_absolutePoints_pdsNegPolarity_iff_exists_coe_eq_double
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hv3 : 3 ≤ v)
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite) (hcard : B.ncard = q + 1) (hq3 : 3 ≤ q + 1)
    (x : ZMod v) :
    x ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
      (pdsMembershipFlipped B v)
      (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
      (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
    ↔ ∃ b ∈ B, (b : ZMod v) = x + x := by
  classical
  -- absolute points ≡ points on the line `-x`, then use the `negLine` characterization
  simpa [polarity_absolutePoints_pdsNegPolarity_eq_negLine
           (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3]
    using (mem_negLine_iff_exists_coe_eq_double B v x)

/-- If `B` is a perfect difference set mod `v`, `v ≠ 0`, and `v` is odd,
then the number of points `x : ZMod v` lying on the line `-x`
is exactly the cardinality of `B`. -/
lemma ncard_points_on_own_negLine_eq_ncardB
    {B : Set ℤ} {v : ℕ} [NeZero v]
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hv : v % 2 = 1)
    (hfin : B.Finite) :
    ({x : ZMod v | x ∈ pdsLine B v (-x)}.ncard) = B.ncard := by
  classical
  -- rewrite membership in the “own line” set
  have h₀ :
      {x : ZMod v | x ∈ pdsLine B v (-x)}
        = {x : ZMod v | ∃ b ∈ B, (b : ZMod v) = x + x} := by
    ext x; simpa using (mem_negLine_iff_exists_coe_eq_double B v x)

  -- switch the witness from `b ∈ B` to `c ∈ pdsResidues B v`
  let Bc : Set (ZMod v) := pdsResidues B v
  have h₁ :
      {x : ZMod v | ∃ b ∈ B, (b : ZMod v) = x + x}
        = {x : ZMod v | ∃ c ∈ Bc, x + x = c} := by
    ext x; constructor
    · intro hx
      rcases hx with ⟨b, hb, hbxx⟩
      refine ⟨(b : ZMod v), ?_, ?_⟩
      · exact ⟨b, hb, rfl⟩
      · simp [hbxx]
    · intro hx
      rcases hx with ⟨c, hc, hxx⟩
      rcases hc with ⟨b, hb, rfl⟩
      exact ⟨b, hb, hxx.symm⟩

  -- count solutions using the “doubling” counting lemma
  have hcount :
      ({x : ZMod v | ∃ c ∈ Bc, x + x = c}.ncard) = Bc.ncard := by
    simpa using (ncard_solutions_double_eq_of_mod_two_eq_one (v:=v) hv Bc)

  -- identify the residue set’s size with `B`’s size
  have hres :
      Bc.ncard = B.ncard := by
    simpa [Bc] using (ncard_pdsResidues_eq_ncard (B:=B) (v:=v) hPDS hfin)

  -- wrap up
  calc
    ({x : ZMod v | x ∈ pdsLine B v (-x)}.ncard)
        = ({x : ZMod v | ∃ b ∈ B, (b : ZMod v) = x + x}.ncard) := by
          simp [h₀]
    _   = ({x : ZMod v | ∃ c ∈ Bc, x + x = c}.ncard) := by
          simp [h₁]
    _   = Bc.ncard := hcount
    _   = B.ncard := hres

/-- In the PDS geometry from `B ⊆ ℕ` modulo `v`, if `v` is odd and `#B = q+1`,
then the set of absolute points of the negation polarity has cardinality `q+1`. -/
lemma ncard_absolutePoints_pdsNegPolarity
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hv3 : 3 ≤ v) (hodd : v % 2 = 1)
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite) (hcard : B.ncard = q + 1) (hq3 : 3 ≤ q + 1) :
    (
      @polarity_absolutePoints (ZMod v) (ZMod v)
        (pdsMembershipFlipped B v)
        (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
        (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
    ).ncard
    = q + 1 := by
  classical
  -- Absolute points are exactly the set `{x | x ∈ pdsLine B v (-x)}`
  have hAbsSet :
      @polarity_absolutePoints (ZMod v) (ZMod v)
        (pdsMembershipFlipped B v)
        (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
        (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
      = {x : ZMod v | x ∈ pdsLine B v (-x)} := rfl
  have h0 :
      {x : ZMod v | x ∈ pdsLine B v (-x)}
        = {x : ZMod v | ∃ b ∈ B, (b : ZMod v) = x + x} := by
    ext x; simpa using (mem_negLine_iff_exists_coe_eq_double B v x)

  -- Switch witnesses `b ∈ B` to residues `c ∈ pdsResidues B v`
  set Bc : Set (ZMod v) := pdsResidues B v with hBcDef
  have h1 :
      {x : ZMod v | ∃ b ∈ B, (b : ZMod v) = x + x}
        = {x : ZMod v | ∃ c ∈ Bc, x + x = c} := by
    ext x; constructor
    · intro hx
      rcases hx with ⟨b, hb, hbxx⟩
      refine ⟨(b : ZMod v), ?_, ?_⟩
      · exact ⟨b, hb, rfl⟩
      · simp [hbxx]
    · intro hx
      rcases hx with ⟨c, hc, hxx⟩
      rcases hc with ⟨b, hb, rfl⟩
      exact ⟨b, hb, hxx.symm⟩

  -- Count solutions by “doubling is bijective” over odd `v`
  have hcount :
      ({x : ZMod v | ∃ c ∈ Bc, x + x = c}.ncard) = Bc.ncard := by
    simpa using (ncard_solutions_double_eq_of_mod_two_eq_one (v := v) hodd Bc)

  -- Identify residue-set size with `B.ncard`
  have hres : Bc.ncard = B.ncard := by
    simpa [hBcDef] using (ncard_pdsResidues_eq_ncard (B := B) (v := v) hPDS hfin)

  -- Wrap up
  calc
    (
      @polarity_absolutePoints (ZMod v) (ZMod v)
        (pdsMembershipFlipped B v)
        (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
        (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
    ).ncard
        = ({x : ZMod v | x ∈ pdsLine B v (-x)}.ncard) := by
          simp [hAbsSet]
    _   = ({x : ZMod v | ∃ b ∈ B, (b : ZMod v) = x + x}.ncard) := by
          simp [h0]
    _   = ({x : ZMod v | ∃ c ∈ Bc, x + x = c}.ncard) := by
          simp [h1]
    _   = Bc.ncard := hcount
    _   = B.ncard := hres
    _   = q + 1 := hcard

/-- **An absolute line carries exactly one absolute point.** -/
lemma polarity_absLine_unique_absPoint
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    (C : Polarity P L) (ℓ : L)
    (hℓ : ℓ ∈ polarity_absoluteLines C) :
    ∃! p : P, p ∈ ℓ ∧ p ∈ polarity_absolutePoints C := by
  classical
  have hPole_on_ℓ : C.φ.symm ℓ ∈ ℓ := hℓ
  refine ⟨C.φ.symm ℓ, ?ex, ?uniq⟩
  · -- existence
    have hφ : C.φ (C.φ.symm ℓ) = ℓ := by simp
    refine And.intro hPole_on_ℓ ?_
    -- absolute: p0 ∈ φ p0 since φ p0 = ℓ and p0 ∈ ℓ
    simpa [polarity_absolutePoints, hφ] using hPole_on_ℓ
  · -- uniqueness
    intro q hq
    rcases hq with ⟨hqℓ, hqabs : q ∈ C.φ q⟩
    have hPole_on_phi_q : C.φ.symm ℓ ∈ C.φ q :=
      (C.preserves_incidence q ℓ).1 hqℓ
    by_cases hqp : q = C.φ.symm ℓ
    · subst hqp
      -- then φ q = ℓ
      simp
    · -- unique line through two distinct points q and the pole
      obtain ⟨m, hm, huniq⟩ :=
        Configuration.HasLines.existsUnique_line (P:=P) (L:=L) q (C.φ.symm ℓ) hqp
      -- both φ q and ℓ contain those two points ⇒ they are that unique line
      have h1 : C.φ q = m := huniq _ ⟨hqabs, hPole_on_phi_q⟩
      have h2 : ℓ = m       := huniq _ ⟨hqℓ,  hPole_on_ℓ⟩
      have hLines : C.φ q = ℓ := by simpa [h2] using h1
      -- conclude q = pole by applying φ⁻¹
      simpa using congrArg C.φ.symm hLines

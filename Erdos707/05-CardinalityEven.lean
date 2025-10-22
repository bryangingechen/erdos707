import Mathlib.GroupTheory.PGroup
import Erdos707.«04-PDSProjectivePlane»

/-
The next big goal is to prove that if f is a fixed-point-free involution
on a finite set S, then the cardinality of S is even.
-/

/-- Our 2-element group (multiplicative wrapper on `ZMod 2`). -/
abbrev C2 := Multiplicative (ZMod 2)

/-- `C2` is a 2-group, via `IsPGroup.of_card` which takes a `Nat.card` hypothesis. -/
lemma isPGroup_C2 : IsPGroup 2 C2 := by
  classical
  -- First put the group order in `Nat.card` form.
  have hNat : Nat.card C2 = 2 := by
    -- `Nat.card` and `Fintype.card` agree when `[Fintype _]`.
    -- `ZMod.card 2 : Fintype.card (ZMod 2) = 2`.
    simp [C2, Nat.card_eq_fintype_card]
  -- Rewrite as a prime power.
  have hPow : Nat.card C2 = 2 ^ 1 := by simp
  -- Now apply the helper.
  simpa using (IsPGroup.of_card (p := 2) (G := C2) (n := 1) hPow)

/-- The `C2`-action induced by an involution `f : S → S`:
`1` acts as `id`, the nontrivial element acts as `f`. -/
def c2Action_smul {S : Type*} (f : S → S) : C2 → S → S :=
  fun g x => if g = (1 : C2) then x else f x

/-- For the `C2`-action defined by `c2Action_smul`, the identity element acts trivially. -/
lemma c2Action_one_smul {S : Type*} (f : S → S) (x : S) :
    c2Action_smul f (1 : C2) x = x := by
  -- `toAdd (1 : C2) = 0`
  have h : (Multiplicative.toAdd (1 : C2) : ZMod 2) = 0 := rfl
  simp [c2Action_smul]

/-- `mul_smul` special case: `g = 1`. -/
lemma c2_mul_smul_one_left
  {S : Type*} (f : S → S) (h : C2) (x : S) :
  c2Action_smul f ((1 : C2) * h) x
    = c2Action_smul f (1 : C2) (c2Action_smul f h x) := by
  -- LHS reduces to `c2Action_smul f h x`; RHS reduces to the same because `1` acts as `id`.
  simp [c2Action_smul]

/-- `mul_smul` special case: `h = 1`. -/
lemma c2_mul_smul_one_right
  {S : Type*} (f : S → S) (g : C2) (x : S) :
  c2Action_smul f (g * (1 : C2)) x
    = c2Action_smul f g (c2Action_smul f (1 : C2) x) := by
  -- LHS reduces to `c2Action_smul f g x`; RHS reduces to the same because `1` acts as `id`.
  simp [c2Action_smul]

lemma c2_mul_nontrivial_nontrivial_eq_one
  {g h : C2} (hg : g ≠ (1 : C2)) (hh : h ≠ (1 : C2)) :
  g * h = (1 : C2) := by
  classical
  -- Turn "g ≠ 1" / "h ≠ 1" into "toAdd g ≠ 0" / "toAdd h ≠ 0".
  have hg0 : Multiplicative.toAdd g ≠ (0 : ZMod 2) := by
    intro h0
    have := congrArg Multiplicative.ofAdd h0
    -- ofAdd (toAdd g) = g, ofAdd 0 = 1
    exact hg (by simpa using this)
  have hh0 : Multiplicative.toAdd h ≠ (0 : ZMod 2) := by
    intro h0
    have := congrArg Multiplicative.ofAdd h0
    exact hh (by simpa using this)

  -- In ZMod 2, nonzero elements are exactly 1. Let `decide` discharge the finite check.
  have nz_eq_one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have hg1 : Multiplicative.toAdd g = (1 : ZMod 2) := nz_eq_one _ hg0
  have hh1 : Multiplicative.toAdd h = (1 : ZMod 2) := nz_eq_one _ hh0

  -- Compute on the additive side: toAdd (g*h) = toAdd g + toAdd h = 1 + 1 = 0.
  have hto0 : Multiplicative.toAdd (g * h) = (0 : ZMod 2) := by
    simp [hg1, hh1, (by decide : (1 : ZMod 2) + 1 = 0)]

  -- Map back: ofAdd (toAdd (g*h)) = ofAdd 0, so g*h = 1.
  have := congrArg Multiplicative.ofAdd hto0
  simpa using this

/-- `mul_smul` special case when both group elements are non-identity,
    assuming pointwise involutivity `∀ x, f (f x) = x`. -/
lemma c2_mul_smul_nontrivial_nontrivial
  {S : Type*} (f : S → S)
  (hff : ∀ x : S, f (f x) = x)
  {g h : C2} (hg : g ≠ (1 : C2)) (hh : h ≠ (1 : C2)) (x : S) :
  c2Action_smul f (g * h) x
    = c2Action_smul f g (c2Action_smul f h x) := by
  -- In `C2`, two non-identity elements multiply to `1`.
  have hmul : g * h = (1 : C2) :=
    c2_mul_nontrivial_nontrivial_eq_one (g := g) (h := h) hg hh
  -- LHS simplifies to `x` (since `g*h = 1`);
  -- RHS simplifies to `f (f x)` (since both `g` and `h` act by `f`);
  -- then use `hff x : f (f x) = x`.
  simp [c2Action_smul, hmul, hg, hh, hff x]

/-- `mul_smul` axiom for the `C2`-action defined by `c2Action_smul`. -/
lemma c2_mul_smul
  {S : Type*} (f : S → S) (hff : ∀ x : S, f (f x) = x)
  (g h : C2) (x : S) :
  c2Action_smul f (g * h) x
    = c2Action_smul f g (c2Action_smul f h x) := by
  classical
  by_cases hg : g = (1 : C2)
  · -- reduce to the `g = 1` special case
    subst hg
    simpa using c2_mul_smul_one_left (S := S) f h x
  · by_cases hh : h = (1 : C2)
    · -- reduce to the `h = 1` special case
      subst hh
      simpa using c2_mul_smul_one_right (S := S) f g x
    · -- both non-identity: then g*h = 1, and RHS becomes f (f x) = x
      have hmul : g * h = (1 : C2) :=
        c2_mul_nontrivial_nontrivial_eq_one (g := g) (h := h) hg hh
      simp [c2Action_smul, hmul, hg, hh, hff x]

/-- If `f` is an involution (pointwise: `∀ x, f (f x) = x`), then
`c2Action_smul f` makes `S` a `MulAction` of `C2`. -/
noncomputable instance c2MulAction
  {S : Type*} (f : S → S) (hff : ∀ x : S, f (f x) = x) :
  MulAction C2 S where
  smul := c2Action_smul f
  one_smul := by
    intro x
    simpa using c2Action_one_smul (S := S) f x
  mul_smul := by
    intro g h x
    simpa using c2_mul_smul (S := S) f hff g h x

/-- For any `C2`-action on a finite type, the cardinal is congruent mod 2
to the number of fixed points. -/
lemma c2_card_modEq_card_fixedPoints_withAction
  {S : Type*} [MulAction C2 S] [Fintype S]
  [Fintype ↑(MulAction.fixedPoints C2 S)] :
  Fintype.card S ≡ Fintype.card ↑(MulAction.fixedPoints C2 S) [MOD 2] := by
  -- deduce from the generic `IsPGroup` theorem for `G=C2, p=2`
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using
    (IsPGroup.card_modEq_card_fixedPoints
      (p := 2) (G := C2) (α := S) isPGroup_C2)

/-- For the `C2`-action coming from an involution `f`, the number of points is
congruent mod 2 to the number of fixed points. -/
lemma c2_card_modEq_card_fixedPoints
  {S : Type*} (f : S → S) (hff : ∀ x : S, f (f x) = x)
  [Fintype S]
  [Fintype (↥(@MulAction.fixedPoints (M := C2) (α := S) _ (c2MulAction (S := S) f hff)))] :
  Fintype.card S ≡
    Fintype.card
      (↥(@MulAction.fixedPoints (M := C2) (α := S) _ (c2MulAction (S := S) f hff))) [MOD 2] := by
  -- Install the specific action `c2MulAction f hff` for this proof.
  letI : MulAction C2 S := c2MulAction (S := S) f hff
  -- Now `MulAction.fixedPoints C2 S` is definitionally the same as the explicit one above.
  simpa using (c2_card_modEq_card_fixedPoints_withAction (S := S))

/-- For the `C2`-action on `S` induced by `f`, if `x` is fixed by the action
(i.e. by every `g : C2`), then `x` is fixed by `f`. -/
lemma c2_action_fixed_implies_f_fixed
  {S : Type*} (f : S → S) (hff : ∀ x : S, f (f x) = x)
  {x : S}
  (hx :
    x ∈ @MulAction.fixedPoints (M := C2) (α := S) _ (c2MulAction (S := S) f hff)) :
  f x = x := by
  classical
  -- Ensure `•` uses the action induced by `f`.
  letI : MulAction C2 S := c2MulAction (S := S) f hff
  -- Unpack the fixed-point predicate.
  have hx' : ∀ g : C2, g • x = x := hx
  -- Pick the nontrivial element of `C2`.
  let t : C2 := Multiplicative.ofAdd (1 : ZMod 2)
  -- Show it's not the identity.
  have hne : t ≠ (1 : C2) := by
    intro h
    -- push the equality to the additive side
    have ht' := congrArg Multiplicative.toAdd h
    -- simplify both sides: `toAdd t = 1`, `toAdd 1 = 0`
    simp [t] at ht'   -- now: ht' : (1 : ZMod 2) = 0
  -- Apply the fixed-point condition at `t`, and compute its action.
  have htx : t • x = x := hx' t
  simpa [c2Action_smul, hne] using htx

/-- For the `C2`-action induced by `f`, if `f x = x` then every group element fixes `x`
(in terms of the action function `c2Action_smul`). -/
lemma c2_all_g_fix_of_fx_eq_x
  {S : Type*} (f : S → S) {x : S} (hfix : f x = x) :
  ∀ g : C2, c2Action_smul f g x = x := by
  intro g
  by_cases hg : g = (1 : C2)
  · -- identity case
    simp [c2Action_smul, hg]
  · -- non-identity acts by `f`
    simp [c2Action_smul, hg, hfix]

/-- For the `C2`-action on `S` induced by `f`, if `f x = x` then `x` is fixed by the action
(i.e. by every `g : C2`).  This proof reuses `c2_all_g_fix_of_fx_eq_x`. -/
lemma c2_f_fixed_implies_action_fixed
  {S : Type*} (f : S → S) (hff : ∀ x : S, f (f x) = x)
  {x : S} (hfix : f x = x) :
  x ∈ @MulAction.fixedPoints (M := C2) (α := S) _ (c2MulAction (S := S) f hff) := by
  -- ensure the `•` here is the action coming from `f`
  letI : MulAction C2 S := c2MulAction (S := S) f hff
  -- Unfold membership in the fixed-points set to the pointwise condition
  change ∀ g : C2, g • x = x
  -- Apply the helper lemma and identify `•` with `c2Action_smul f`
  intro g
  simpa using (c2_all_g_fix_of_fx_eq_x (S := S) f (x := x) hfix g)

/-- For the `C2`-action on `S` induced by `f`, a point `x` is fixed by the action
iff it is a fixed point of `f`. (Note: `hff` is only needed to build the action.) -/
lemma c2_fixedPoints_iff_pointwise
  {S : Type*} (f : S → S) (hff : ∀ x : S, f (f x) = x) (x : S) :
  x ∈ (@MulAction.fixedPoints (M := C2) (α := S) _ (c2MulAction (S := S) f hff)) ↔
    f x = x := by
  constructor
  · -- (→) fixed by the action ⇒ fixed by `f`
    intro hx
    exact c2_action_fixed_implies_f_fixed (S := S) f hff (x := x) hx
  · -- (←) fixed by `f` ⇒ fixed by the action
    intro hfix
    exact c2_f_fixed_implies_action_fixed (S := S) f hff (x := x) hfix

/-- If `f` has no fixed points (i.e. `∀ x, f x ≠ x`), then the fixed-point set for the
`C2`-action induced by `f` is empty. -/
lemma c2_fixedPoints_empty_of_no_pointwise_fixes
  {S : Type*} (f : S → S) (hff : ∀ x : S, f (f x) = x)
  (hno : ∀ x : S, f x ≠ x) :
  @MulAction.fixedPoints (M := C2) (α := S) _ (c2MulAction (S := S) f hff)
    = (∅ : Set S) := by
  -- Use the new name: `Set.eq_empty_iff_forall_notMem`
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' : f x = x :=
    (c2_fixedPoints_iff_pointwise (S := S) f hff x).mp hx
  exact (hno x) hx'

/-- If `f` has no fixed points (i.e. `∀ x, f x ≠ x`), then we have
`card S ≡ 0 [MOD 2]`. -/
lemma c2_card_modEq_zero_of_no_pointwise_fixes
  {S : Type*} (f : S → S) (hff : ∀ x : S, f (f x) = x)
  (hno : ∀ x : S, f x ≠ x)
  [Fintype S] :
  Fintype.card S ≡ 0 [MOD 2] := by
  classical
  -- The fixed-point set for this action is empty.
  have hEmpty :
      @MulAction.fixedPoints (M := C2) (α := S) _ (c2MulAction (S := S) f hff)
        = (∅ : Set S) :=
    c2_fixedPoints_empty_of_no_pointwise_fixes (S := S) f hff hno

  -- Provide a `Fintype` instance for that (empty) fixed-points subtype.
  -- We rewrite to `↥(∅ : Set S)`, which is finitely enumerable.
  haveI :
      Fintype
        (↥(@MulAction.fixedPoints (M := C2) (α := S) _
              (c2MulAction (S := S) f hff))) := by
    simpa [hEmpty] using
      (inferInstance : Fintype (↥(∅ : Set S)))

  -- Apply the specialized congruence and collapse RHS to `0`.
  have hc := c2_card_modEq_card_fixedPoints (S := S) f hff
  simpa [hEmpty] using hc

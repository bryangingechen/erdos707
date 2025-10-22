import Mathlib.Data.Finite.Prod
import Mathlib.Data.Set.Card
import Erdos707.«01-Basic»

/-
From here until the main theorems, we just prove a lot of stuff about
perfect difference sets, basically building up a lot of structure as
cyclic projective planes.
-/

lemma card_zmod (v : ℕ) [NeZero v] :
    Fintype.card (ZMod v) = v := by
  simp

/-- If a finite set `S` has cardinality `v` and contains `0`,
then removing `0` drops the cardinality by one. -/
lemma ncard_diff_singleton_zero
  {α : Type*} [Zero α]
  {S : Set α} {v : ℕ}
  (hfin : S.Finite) (hcard : S.ncard = v) (h0 : (0 : α) ∈ S) :
  (S \ {0}).ncard = v - 1 := by
  -- From mathlib: (S \ {0}).ncard + 1 = S.ncard
  have hplus :
      (S \ {0}).ncard + 1 = S.ncard := by
    simpa using
      (Set.ncard_diff_singleton_add_one (s := S) (a := (0 : α)) (hs := hfin) h0)
  -- Subtract 1 on both sides
  have : (S \ {0}).ncard = S.ncard - 1 := by
    simpa [Nat.add_sub_cancel] using congrArg (fun n => n - 1) hplus
  -- Replace `S.ncard` with `v`
  simpa [hcard] using this

/-- Same statement, written with a set-builder predicate `{x ∈ S | x ≠ 0}`. -/
lemma ncard_subset_ne_zero
  {α : Type*} [Zero α] [DecidableEq α]
  {S : Set α} {v : ℕ}
  (hfin : S.Finite) (hcard : S.ncard = v) (h0 : (0 : α) ∈ S) :
  ({x : α | x ∈ S ∧ x ≠ 0}).ncard = v - 1 := by
  classical
  -- Identify `{x ∈ S | x ≠ 0}` with `S \ {0}`
  have hEq : ({x : α | x ∈ S ∧ x ≠ 0} : Set α) = (S \ {0}) := by
    ext x; constructor <;> intro hx
    · rcases hx with ⟨hxS, hx0⟩
      exact ⟨hxS, by simpa [Set.mem_singleton_iff]⟩
    · rcases hx with ⟨hxS, hxnot⟩
      exact ⟨hxS, by simpa [Set.mem_singleton_iff] using hxnot⟩
  -- Now apply the “remove 0 drops cardinality by 1” lemma
  have h := ncard_diff_singleton_zero (α := α) (S := S) (v := v) hfin hcard h0
  simpa [hEq] using h

/-- Over `ZMod v` with `v ≠ 0`, the set of nonzero residues has cardinality `v - 1`. -/
lemma ncard_nonzero_zmod (v : ℕ) [NeZero v] :
    ({x : ZMod v | x ≠ 0} : Set (ZMod v)).ncard = v - 1 := by
  classical
  -- Use the general “remove 0 drops cardinality by 1” lemma on `S = univ`.
  have hfin  : (Set.univ : Set (ZMod v)).Finite := Set.finite_univ
  have hcard : (Set.univ : Set (ZMod v)).ncard = v := by
    -- `(univ).ncard = Fintype.card`, and `Fintype.card (ZMod v) = v` for `v ≠ 0`.
    simp
  have h0 : (0 : ZMod v) ∈ (Set.univ : Set (ZMod v)) := by simp
  -- Apply the set-builder version with `S = univ`, then simplify `{x ∈ univ | x ≠ 0}`.
  simpa [Set.mem_univ, true_and] using
    (ncard_subset_ne_zero (α := ZMod v) (S := (Set.univ : Set (ZMod v))) (v := v) hfin hcard h0)

/-- If `B` is infinite, then `B.offDiag` is infinite. -/
lemma infinite_offDiag_of_infinite
  {α : Type*} [DecidableEq α] {B : Set α} (hB : B.Infinite) :
  (B.offDiag).Infinite := by
  classical
  -- pick a point b₀ ∈ B
  obtain ⟨b0, hb0⟩ := hB.nonempty
  -- removing a finite set `{b0}` from an infinite set keeps it infinite
  have hInfDiff : (B \ {b0}).Infinite :=
    hB.diff (Set.finite_singleton b0)

  -- injective map sending x ↦ (x, b0)
  let f : α → α × α := fun x => (x, b0)
  have hf : Set.InjOn f (B \ {b0}) := by
    intro x hx y hy hxy
    -- equality of ordered pairs gives equality of first components
    exact congrArg Prod.fst hxy

  -- the image of an infinite set under an injective map is infinite
  have himg : (f '' (B \ {b0})).Infinite := hInfDiff.image hf

  -- this image sits inside B.offDiag
  have hsub : f '' (B \ {b0}) ⊆ B.offDiag := by
    intro p hp
    rcases hp with ⟨x, hx, rfl⟩
    rcases hx with ⟨hxB, hxne⟩
    have hb0B : b0 ∈ B := hb0
    have hx_ne_b0 : x ≠ b0 := by
      -- from x ∉ {b0}
      simpa [Set.mem_singleton_iff] using hxne
    -- unpack offDiag definition: p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2
    exact ⟨hxB, hb0B, by simpa using hx_ne_b0⟩

  -- a superset of an infinite set is infinite
  exact himg.mono hsub

/-- If `v ≠ 0`, then the set of nonzero residues in `ZMod v` is finite. -/
lemma finite_nonzero_zmod (v : ℕ) [NeZero v] :
  ({x : ZMod v | x ≠ 0} : Set (ZMod v)).Finite := by
  classical
  -- `ZMod v` is a finite type under `[NeZero v]`, so `univ` is finite
  have hUniv : (Set.univ : Set (ZMod v)).Finite := Set.finite_univ
  -- Any subset of a finite set is finite
  exact hUniv.subset (by intro x hx; trivial)

/-- If `B` is infinite and `S` is finite, there cannot be a bijection (in the `BijOn` sense)
from `B.offDiag` to `S`. -/
lemma no_bijOn_offDiag_to_finite_of_infinite
  {α β : Type*} {B : Set α} {S : Set β}
  (hB : B.Infinite) (hS : S.Finite) (f : α × α → β) :
  ¬ (B.offDiag).BijOn f S := by
  classical
  intro hBij
  -- `B.offDiag` is infinite.
  have hOffInf : (B.offDiag).Infinite :=
    infinite_offDiag_of_infinite (B := B) hB
  -- Injective image of an infinite set is infinite.
  have hImgInf : (f '' B.offDiag).Infinite :=
    hOffInf.image hBij.injOn
  -- But the image equals `S`, which is finite.
  have hImgFin : (f '' B.offDiag).Finite := by
    simpa [hBij.image_eq] using hS
  -- Finish via option (C): `Infinite` is (defeq) `¬ Finite` in many mathlib versions.
  change ¬ (f '' B.offDiag).Finite at hImgInf
  exact hImgInf hImgFin

/-- If `B` is a perfect difference set modulo `v` and `v ≠ 0`, then `B` is finite. -/
lemma IsPerfectDifferenceSetModulo.finite
  {B : Set ℤ} {v : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v) :
  B.Finite := by
  classical
  -- Either `B` is finite (done) or infinite (derive a contradiction).
  rcases Set.finite_or_infinite (s := B) with hfin | hinf
  · exact hfin
  -- If `B` were infinite, there cannot be a `BijOn` from `B.offDiag` to a finite set.
  · have hNo :
        ¬ (B.offDiag).BijOn
            (fun ab : ℤ × ℤ => (ab.1 : ZMod v) - (ab.2 : ZMod v))
            ({x : ZMod v | x ≠ 0} : Set (ZMod v)) :=
      no_bijOn_offDiag_to_finite_of_infinite
        (B := B) (S := ({x : ZMod v | x ≠ 0} : Set (ZMod v)))
        hinf (finite_nonzero_zmod v)
        (fun ab => (ab.1 : ZMod v) - (ab.2 : ZMod v))
    -- But `h` is exactly such a bijection, contradiction.
    exact (hNo h).elim

/-- Seemingly an extremely useful lemma? -/
lemma ncard_toFinset
  {α : Type*} [DecidableEq α] {S : Set α}
  (hS : S.Finite) :
  S.ncard = hS.toFinset.card := by
  classical
  simpa using (Set.ncard_eq_toFinset_card (s := S) (hs := hS))

/-- If a finset `T` has cardinality `x`, then `T.offDiag` has cardinality `x*x - x`
(= `x * (x - 1)`). -/
lemma card_offDiag_of_card
  {α : Type*} [DecidableEq α] {T : Finset α} {x : ℕ}
  (hx : T.card = x) :
  T.offDiag.card = x * x - x := by
  classical
  calc
    T.offDiag.card = T.card * T.card - T.card := Finset.offDiag_card (s := T)
    _                = x * x - x               := by simp [hx]

/-- As sets, `(↑T : Set α).offDiag = ↑(T.offDiag)`. -/
lemma coe_offDiag_finset
  {α : Type*} [DecidableEq α] (T : Finset α) :
  ((↑T : Set α).offDiag : Set (α × α)) = (↑(T.offDiag) : Set (α × α)) := by
  classical
  ext p
  rcases p with ⟨a, b⟩
  -- LHS: `(a,b) ∈ (↑T).offDiag` ↔ `a ∈ T ∧ b ∈ T ∧ a ≠ b`
  -- RHS: `(a,b) ∈ ↑(T.offDiag)` ↔ `(a,b) ∈ (T.product T).filter (fun p => p.fst ≠ p.snd)`
  --     ↔ `a ∈ T ∧ b ∈ T ∧ a ≠ b`
  simp [Set.offDiag, Finset.offDiag, Finset.mem_coe,
        Finset.mem_product, and_left_comm, and_comm]

/-- If `B` is finite with cardinality `x`, then `B.offDiag` has cardinality `x*x - x`
(= `x * (x - 1)`). -/
lemma ncard_offDiag_of_card
  {α : Type*} [DecidableEq α]
  {B : Set α} {x : ℕ}
  (hfin : B.Finite) (hcard : B.ncard = x) :
  (B.offDiag).ncard = x * x - x := by
  classical
  -- Turn `B` into a finset
  let T : Finset α := hfin.toFinset

  -- `B.ncard = T.card`, hence `T.card = x`
  have hBn : B.ncard = T.card := by
    simpa [Set.ncard_eq_toFinset_card, T]
      using (Set.ncard_eq_toFinset_card (s := B) (hs := hfin))
  have hT : T.card = x := by simpa [hBn] using hcard

  -- Replace `B` by `↑T` and then use the finset lemma
  have hBcoe : (↑T : Set α) = B := by
    ext a; simp [T]

  -- As sets, `(↑T).offDiag = ↑(T.offDiag)`
  have hOffEq :
      (B.offDiag : Set (α × α)) = (↑(T.offDiag) : Set (α × α)) := by
    simp [hBcoe]

  calc
    (B.offDiag).ncard
        = ((↑(T.offDiag) : Set (α × α))).ncard := by
            simp [hOffEq]
    _   = T.offDiag.card := by
            -- `ncard` of a coerced finset equals its `card`
            simpa using (Set.ncard_coe_finset (s := T.offDiag))
    _   = x * x - x := by
            -- your finset lemma
            simp [hT]

/-- If `B` is finite with cardinality `q + 1`, then `B.offDiag` has cardinality `q*q + q`. -/
lemma ncard_offDiag_of_card_succ
  {α : Type*} [DecidableEq α]
  {B : Set α} {q : ℕ}
  (hfin : B.Finite) (hcard : B.ncard = q + 1) :
  (B.offDiag).ncard = q*q + q := by
  classical
  -- Start from the general `x*x - x` lemma with `x = q + 1`
  have h := ncard_offDiag_of_card (α := α) (B := B) (x := q + 1) hfin hcard
  -- Now simplify `(q+1)*(q+1) - (q+1)` to `q*q + q`
  calc
    (B.offDiag).ncard
        = (q + 1) * (q + 1) - (q + 1) := by simpa using h
    _   = ((q + 1) * q + (q + 1) * 1) - (q + 1) := by
            simp [Nat.mul_add]
    _   = (((q*q) + (1*q)) + (q + 1)) - (q + 1) := by
            simp [Nat.add_mul]
    _   = q*q + q := by
            -- turn `1*q` into `q`, reassociate, then cancel `+(q+1)` with `-(q+1)`
            simpa [Nat.one_mul, Nat.add_assoc] using
              (Nat.add_sub_cancel (q*q + q) (q + 1))

/-- If `B` is a perfect difference set modulo `v`, `v ≠ 0`, and `B.ncard = q + 1`,
then `q*q + q + 1 = v`. -/
lemma IsPerfectDifferenceSetModulo.card_param_eq_succ
  {B : Set ℤ} {v q : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v)
  (hfin : B.Finite) (hcard : B.ncard = q + 1) :
  q*q + q + 1 = v := by
  classical
  -- Target set of the bijection
  set S : Set (ZMod v) := {x : ZMod v | x ≠ 0}

  -- Left side via your `(q+1)` lemma
  have hLHS : (B.offDiag).ncard = q*q + q :=
    ncard_offDiag_of_card_succ (α := ℤ) (B := B) (q := q) hfin hcard

  -- Finiteness witnesses and finsets
  have hOffFin : (B.offDiag).Finite :=
    (hfin.prod hfin).subset (by intro p hp; exact ⟨hp.1, hp.2.1⟩)
  let s : Finset (ℤ × ℤ) := hOffFin.toFinset
  let t : Finset (ZMod v) := (finite_nonzero_zmod v).toFinset

  have hs : (↑s : Set (ℤ × ℤ)) = B.offDiag := by
    ext p; simp [s]
  have ht : (↑t : Set (ZMod v)) = S := by
    ext x; simp [t, S]

  -- Transport the bijection to finset-underlying sets; deduce equal cards
  have hBij' :
      (↑s : Set (ℤ × ℤ)).BijOn (fun (a,b) => (a - b : ZMod v)) (↑t : Set (ZMod v)) := by
    simpa [hs, ht, IsPerfectDifferenceSetModulo, S] using h
  have hCards : s.card = t.card := hBij'.finsetCard_eq

  -- Convert `card` ↔ `ncard`
  have hnDom : (B.offDiag).ncard = s.card := by
    simpa [hs] using (Set.ncard_coe_finset (s := s))
  have hnCod : S.ncard = t.card := by
    simpa [ht] using (Set.ncard_coe_finset (s := t))

  -- Thus `(B.offDiag).ncard = S.ncard`
  have hEqNC : (B.offDiag).ncard = S.ncard := by
    simpa [hnDom, hnCod] using hCards

  -- Right side via your `ZMod` lemma
  have hRHS : S.ncard = v - 1 := by
    simpa [S] using (ncard_nonzero_zmod v)

  -- First get `q*q + q = v - 1`
  have hEq : q*q + q = v - 1 := by
    calc
      q*q + q = (B.offDiag).ncard := by simp [hLHS]
      _       = S.ncard            := hEqNC
      _       = v - 1              := hRHS

  -- Then add 1 to both sides
  have hv0 : v ≠ 0 := (inferInstance : NeZero v).out
  have hv  : 1 ≤ v := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hv0)
  calc
    q*q + q + 1 = (v - 1) + 1 := by simp [hEq]
    _           = v           := Nat.sub_add_cancel hv

/-- From `q*q + q + 1 = v`, deduce `v % 2 = 1` by a case split on `q % 2`. -/
lemma IsPerfectDifferenceSetModulo.mod_two_eq_one
  {B : Set ℤ} {v q : ℕ} [NeZero v]
  (h : IsPerfectDifferenceSetModulo B v)
  (hfin : B.Finite) (hcard : B.ncard = q + 1) :
  v % 2 = 1 := by
  classical
  -- From the previous lemma we have the exact value of `v`.
  have hv : q*q + q + 1 = v :=
    IsPerfectDifferenceSetModulo.card_param_eq_succ
      (B := B) (v := v) (q := q) h hfin hcard

  -- Split on `q % 2`.
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq
  · -- Case `q % 2 = 0`
    have hq2 : (q*q) % 2 = 0 := by
      -- (q*q) % 2 = ((q%2)*(q%2)) % 2 = (0*0) % 2 = 0
      simpa [hq] using (Nat.mul_mod q q 2)
    have hsum0 : (q*q + q) % 2 = 0 := by
      calc
        (q*q + q) % 2
            = ((q*q) % 2 + q % 2) % 2 := by
                simp [Nat.add_mod]
        _   = (0 + 0) % 2 := by simp [hq2, hq]
        _   = 0 := by simp
    calc
      v % 2 = (q*q + q + 1) % 2 := by simp [hv]
      _     = ((q*q + q) % 2 + (1 % 2)) % 2 := by
                simp [Nat.add_mod]
      _     = (0 + 1) % 2 := by simp [hsum0]
      _     = 1 := by simp
  · -- Case `q % 2 = 1`
    have hq2 : (q*q) % 2 = 1 := by
      -- (q*q) % 2 = ((q%2)*(q%2)) % 2 = (1*1) % 2 = 1
      simpa [hq] using (Nat.mul_mod q q 2)
    have hsum0 : (q*q + q) % 2 = 0 := by
      calc
        (q*q + q) % 2
            = ((q*q) % 2 + q % 2) % 2 := by
                simp [Nat.add_mod]
        _   = (1 + 1) % 2 := by simp [hq2, hq]
        _   = 0 := by simp
    calc
      v % 2 = (q*q + q + 1) % 2 := by simp [hv]
      _     = ((q*q + q) % 2 + (1 % 2)) % 2 := by
                simp [Nat.add_mod]
      _     = (0 + 1) % 2 := by simp [hsum0]
      _     = 1 := by simp

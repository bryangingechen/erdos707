import Erdos707.«09-MoreProjectivePlaneGeometry»

/-- If `v = q^2 + q + 1` and `4 ≤ q`, then `21 ≤ v`. -/
lemma twentyone_le_of_v_eq_qsq_add_q_add_one
    {q v : ℕ} (hv : v = q * q + q + 1) (hq : 4 ≤ q) : 21 ≤ v := by
  -- From `4 ≤ q` we get `16 ≤ q*q`
  have h16 : 16 ≤ q*q := by
    -- this is `4*4 ≤ q*q`
    simpa using Nat.mul_le_mul hq hq
  -- Add `4 ≤ q` to both sides: `20 ≤ q*q + q`
  have h20 : 20 ≤ q*q + q := by
    have := Nat.add_le_add h16 hq
    -- `16 + 4 = 20`
    simpa using this
  -- Add 1 to both sides: `21 ≤ q*q + q + 1`
  have h21 : 21 ≤ q*q + q + 1 := Nat.succ_le_succ h20
  -- Rewriting `v`
  simpa [hv, Nat.add_assoc] using h21

/-- If `21 ≤ v`, then the residues `1` and `13` are distinct modulo `v`. -/
lemma mod_ne_one_thirteen_of_twentyone_le {v : ℕ} (hv : 21 ≤ v) :
    1 % v ≠ 13 % v := by
  -- `1 < 13`
  have h1lt13 : 1 < 13 := by decide
  -- From `21 ≤ v` we get `13 < v`
  have h13ltv : 13 < v := lt_of_lt_of_le (by decide : 13 < 21) hv
  -- Apply your lemma with `a = 1`, `b = 13`
  exact mod_ne_of_lt_chain (a := 1) (b := 13) h1lt13 h13ltv

/-- In `ZMod v`, `a - b = c - d` iff `a + d = c + b` (same order as mathlib). -/
lemma zmod_sub_eq_sub_iff_add_eq_add {v : ℕ}
    (a b c d : ZMod v) :
    a - b = c - d ↔ a + d = c + b := by
  -- Specialize the mathlib lemma by annotating its type.
  simpa using
    (sub_eq_sub_iff_add_eq_add : a - b = c - d ↔ a + d = c + b)

/-- In `ZMod v`, we have `(1 + 16) = (13 + 4)`. -/
lemma one_add_sixteen_eq_thirteen_add_four (v : ℕ) :
    ((1 : ZMod v) + (16 : ZMod v)) = (13 : ZMod v) + (4 : ZMod v) := by
  -- `Nat` equality: `1 + 16 = 13 + 4`
  have hnat : (1 + 16 : ℕ) = 13 + 4 := by decide
  calc
    (1 : ZMod v) + 16
        = ((1 + 16 : ℕ) : ZMod v) := by
            -- use `Nat.cast_add` in the symmetric direction
            simpa [Nat.cast_add] using
              (Nat.cast_add (R := ZMod v) 1 16).symm
    _   = ((13 + 4 : ℕ) : ZMod v) := by
            simp [hnat]
    _   = (13 : ZMod v) + 4 := by
            simpa [Nat.cast_add] using
              (Nat.cast_add (R := ZMod v) 13 4)

/-- In `ZMod v`, we have `(1 - 4) = (13 - 16)`. -/
lemma one_sub_four_eq_thirteen_sub_sixteen (v : ℕ) :
    ((1 : ZMod v) - (4 : ZMod v)) = (13 : ZMod v) - (16 : ZMod v) := by
  -- From `a - b = c - d ↔ a + d = c + b`, apply the ⇒ direction (mpr) with the sum equality.
  have hadd : (1 : ZMod v) + 16 = (13 : ZMod v) + 4 :=
    one_add_sixteen_eq_thirteen_add_four v
  exact
    (zmod_sub_eq_sub_iff_add_eq_add
        (v := v) (a := (1 : ZMod v)) (b := (4 : ZMod v))
        (c := (13 : ZMod v)) (d := (16 : ZMod v))).mpr hadd

/-- If `1,4,13,16 ∈ B`, then `B` is **not** a perfect difference set modulo `v`. -/
lemma not_pds_of_mem_1_4_13_16
    {B : Set ℤ} {v : ℕ}
    (h1 : 1 ∈ B) (h4 : 4 ∈ B)
    (h13 : 13 ∈ B) (h16 : 16 ∈ B) :
    ¬ IsPerfectDifferenceSetModulo B v := by
  classical
  intro hPDS
  -- The PDS hypothesis is exactly a `BijOn` for `f (a,b) = (a - b : ZMod v)`
  have hBij :
      B.offDiag.BijOn (fun (a, b) => (a - b : ZMod v)) {x : ZMod v | x ≠ 0} := hPDS
  have hInj : Set.InjOn (fun (a, b) => (a - b : ZMod v)) B.offDiag := hBij.injOn

  -- Both pairs `(1,4)` and `(13,16)` lie in `B.offDiag`
  have h14_off : (1, 4) ∈ B.offDiag := by
    -- `Set.offDiag` = `{(a,b) | a ∈ B ∧ b ∈ B ∧ a ≠ b}`
    simp [Set.offDiag, Set.mem_setOf_eq, h1, h4]
  have h1316_off : (13, 16) ∈ B.offDiag := by
    simp [Set.offDiag, Set.mem_setOf_eq, h13, h16]

  -- Their images under `f (a,b) = a - b` are equal, by your lemma:
  have h_sub :
      ((1 : ZMod v) - (4 : ZMod v)) = (13 : ZMod v) - (16 : ZMod v) :=
    one_sub_four_eq_thirteen_sub_sixteen (v := v)

  -- Transport to the lambda-applied form
  have himg_eq :
      (fun (p : ℤ × ℤ) => (p.1 - p.2 : ZMod v)) (1, 4)
        =
      (fun (p : ℤ × ℤ) => (p.1 - p.2 : ZMod v)) (13, 16) := by
    simpa using h_sub

  -- Injectivity on `B.offDiag` now forces the pairs to be equal — contradiction.
  have : ((1 : ℤ), (4 : ℤ)) = (13, 16) := hInj h14_off h1316_off himg_eq
  exact by cases this

/-- If `16` is represented in `B` modulo `v` and `21 ≤ v`, then that representative
is not `13`.  Here `b : ℤ` while `v : ℕ`. -/
lemma ne_thirteen_of_rep16_of_twentyone_le {v : ℕ} {b : ℤ}
    (hv21 : 21 ≤ v) (hb16 : (b : ZMod v) = (16 : ZMod v)) :
    b ≠ 13 := by
  intro hb
  subst hb
  -- we need `v ≠ 0` and the chain `13 < 16 < v`
  have hv_pos : 0 < v := Nat.lt_of_lt_of_le (by decide : 0 < 21) hv21
  haveI : NeZero v := ⟨ne_of_gt hv_pos⟩
  have h16v : 16 < v := Nat.lt_of_lt_of_le (by decide : 16 < 21) hv21
  have h13lt16 : 13 < 16 := by decide
  -- `(13 : ZMod v) ≠ (16 : ZMod v)` since `0 ≤ 13 < 16 < v`
  have hne : (13 : ZMod v) ≠ (16 : ZMod v) :=
    zmod_coe_ne_of_lt_chain (a := 13) (b := 16) (v := v) h13lt16 h16v
  -- After `subst`, `(b : ZMod v)` is `((13 : ℤ) : ZMod v)`; simplify it to `(13 : ZMod v)`.
  have hb16' : (13 : ZMod v) = (16 : ZMod v) := by
    simpa using hb16
  exact hne hb16'

/-- Existential packaging: if `16` is represented in `B` modulo `v` and `21 ≤ v`,
then that representative is not `13`. -/
lemma exists_rep16_implies_ne_thirteen_of_twentyone_le
    {B : Set ℤ} {v : ℕ}
    (hv21 : 21 ≤ v) :
    ∀ {b}, b ∈ B → (b : ZMod v) = (16 : ZMod v) → b ≠ 13 := by
  intro b _ hb16
  exact ne_thirteen_of_rep16_of_twentyone_le (hv21 := hv21) (hb16 := hb16)

/-- If `1,4,13 ∈ B` and `16` is represented in `B` modulo `v`, then `B` is **not**
a perfect difference set modulo `v`.  We assume `21 ≤ v` so that a representative of
`16` cannot be `13`, ensuring `(13,b) ∈ B.offDiag`. -/
lemma not_pds_of_mem_1_4_13_and_rep16
    {B : Set ℤ} {v : ℕ}
    (hv21 : 21 ≤ v)
    (h1 : 1 ∈ B) (h4 : 4 ∈ B) (h13 : 13 ∈ B)
    (h16rep : ∃ b ∈ B, (b : ZMod v) = (16 : ZMod v)) :
    ¬ IsPerfectDifferenceSetModulo B v := by
  classical
  intro hPDS
  -- `IsPerfectDifferenceSetModulo` is a `BijOn` for `f(a,b) = (a - b : ZMod v)` on `B.offDiag`
  have hBij :
      B.offDiag.BijOn (fun (a, b) => (a - b : ZMod v)) {x : ZMod v | x ≠ 0} := hPDS
  have hInj : Set.InjOn (fun (a, b) => (a - b : ZMod v)) B.offDiag := hBij.injOn

  -- Choose a representative `b ∈ B` with `(b : ZMod v) = 16`
  obtain ⟨b, hbB, hb16⟩ := h16rep

  -- Use the provided lemma to exclude `b = 13`
  have hb_ne_13 : b ≠ 13 :=
    ne_thirteen_of_rep16_of_twentyone_le (v := v) (b := b) hv21 hb16
  have h13_ne_b : 13 ≠ b := by simpa [ne_comm] using hb_ne_13

  -- Both pairs `(1,4)` and `(13,b)` lie in `B.offDiag`
  have h14_off : (1, 4) ∈ B.offDiag := by
    simp [Set.offDiag, Set.mem_setOf_eq, h1, h4]
  have h13b_off : (13, b) ∈ B.offDiag := by
    simp [Set.offDiag, Set.mem_setOf_eq, h13, hbB, h13_ne_b]

  -- Their images under `f(a,b) = a - b` are equal:
  -- Use `(1 - 4) = (13 - 16)` and rewrite `16` to `b` via `hb16`.
  have h_sub :
      ((1 : ZMod v) - (4 : ZMod v))
        = (13 : ZMod v) - (b : ZMod v) := by
    simpa [hb16.symm] using one_sub_four_eq_thirteen_sub_sixteen (v := v)

  -- Put in lambda form
  have himg_eq :
      (fun (p : ℤ × ℤ) => (p.1 - p.2 : ZMod v)) (1, 4)
        =
      (fun (p : ℤ × ℤ) => (p.1 - p.2 : ZMod v)) (13, b) := by
    simpa using h_sub

  -- Injectivity on `B.offDiag` forces `(1,4) = (13,b)`, contradiction (`1 ≠ 13`).
  have : ((1 : ℤ), 4) = (13, b) := hInj h14_off h13b_off himg_eq
  have : (1 : ℤ) = 13 := congrArg Prod.fst this
  exact (by decide : (1 : ℤ) ≠ 13) this

/-- If `B` is finite of size `q+1`, contains `1,2,4,8,13`, and `v ≠ 0`,
then `B` is **not** a perfect difference set modulo `v`. -/
lemma not_pds_of_mem_1_2_4_8_13_no_v_eq
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hfin : B.Finite)
    (hcard : B.ncard = q + 1)
    (h1 : 1 ∈ B) (h2 : 2 ∈ B) (h4 : 4 ∈ B) (h8 : 8 ∈ B) (h13 : 13 ∈ B) :
    ¬ IsPerfectDifferenceSetModulo B v := by
  intro hPDS
  -- From the five specific elements we get `q ≥ 4`.
  have hq4 : 4 ≤ q :=
    q_ge_four_of_mem_1_2_4_8_13 (hfin := hfin) (hcard := hcard)
      (h1 := h1) (h2 := h2) (h4 := h4) (h8 := h8) (h13 := h13)

  -- From PDS + `v ≠ 0` + `#B = q+1`, we get `q*q + q + 1 = v`.
  have hv_eq : q*q + q + 1 = v :=
    IsPerfectDifferenceSetModulo.card_param_eq_succ
      (B := B) (v := v) (q := q) (h := hPDS) (hfin := hfin) (hcard := hcard)

  -- Hence `21 ≤ v`.
  have hv21 : 21 ≤ v :=
    twentyone_le_of_v_eq_qsq_add_q_add_one (hv := hv_eq.symm) (hq := hq4)

  -- We also need `3 ≤ v` and `3 ≤ q+1` for the residue-16 lemma.
  have hv3 : 3 ≤ v := le_trans (by decide : 3 ≤ 21) hv21
  have hq2 : 2 ≤ q := le_trans (by decide : 2 ≤ 4) hq4
  have hq3 : 3 ≤ q + 1 := Nat.succ_le_succ hq2

  -- From PDS and `1,2,4,8 ∈ B`, the residue `16` is represented in `B`.
  obtain ⟨b, hbB, hb16⟩ :
      ∃ b ∈ B, (b : ZMod v) = (16 : ZMod v) :=
    residue16_in_B_of_pds_mem_1_2_4_8
      (hv3 := hv3) (hPDS := hPDS) (hfin := hfin) (hcard := hcard)
      (hq3 := hq3) (h1 := h1) (h2 := h2) (h4 := h4) (h8 := h8)

  -- Now contradict PDS using the 1-4-13-and-rep16 obstruction at `21 ≤ v`.
  exact (not_pds_of_mem_1_4_13_and_rep16
            (hv21 := hv21) (h1 := h1) (h4 := h4) (h13 := h13)
            (h16rep := ⟨b, hbB, hb16⟩)) hPDS

/-- If `v ≠ 0` and `1,2,4,8,13 ∈ B`, then assuming `B` is a perfect difference set modulo `v`
leads to a contradiction. -/
lemma no_pds_with_1_2_4_8_13_members_false
    {B : Set ℤ} {v : ℕ} [NeZero v]
    (h1 : 1 ∈ B) (h2 : 2 ∈ B) (h4 : 4 ∈ B) (h8 : 8 ∈ B) (h13 : 13 ∈ B)
    (hPDS : IsPerfectDifferenceSetModulo B v) :
    False := by
  classical
  -- `B` is finite under a PDS hypothesis.
  have hfin : B.Finite := IsPerfectDifferenceSetModulo.finite (B := B) (v := v) hPDS
  -- Since `1 ∈ B`, we know `1 ≤ B.ncard`.
  have hpos : 1 ≤ B.ncard :=
    x_ge_1_of_mem_1 (hfin := hfin) (hcard := rfl) (h1 := h1)
  -- Write `B.ncard = q + 1` with `q := B.ncard - 1`.
  let q : ℕ := B.ncard - 1
  have hcard' : B.ncard = q + 1 := by
    have : (B.ncard - 1) + 1 = B.ncard := Nat.sub_add_cancel hpos
    simpa [q] using this.symm
  -- Apply your obstruction lemma to contradict `hPDS`.
  have hnot :
      ¬ IsPerfectDifferenceSetModulo B v :=
    not_pds_of_mem_1_2_4_8_13_no_v_eq
      (v := v) (q := q)
      (hfin := hfin) (hcard := hcard') (h1 := h1) (h2 := h2) (h4 := h4) (h8 := h8) (h13 := h13)
  exact hnot hPDS

/-- If `-8, -6, 0, 4 ∈ B`, then `-4, -3, 0, 2 : ZMod v` are **absolute**
for the negation polarity. -/
lemma abs_neg4_neg3_0_2_of_mem_neg8_neg6_0_4
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hv3 : 3 ≤ v)
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite) (hcard : B.ncard = q + 1) (hq3 : 3 ≤ q + 1)
    (hneg8 : (-8 : ℤ) ∈ B) (hneg6 : (-6 : ℤ) ∈ B)
    (h0 : (0 : ℤ) ∈ B) (h4 : (4 : ℤ) ∈ B) :
    (-4 : ZMod v) ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
      (pdsMembershipFlipped B v)
      (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
      (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
    ∧
    (-3 : ZMod v) ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
      (pdsMembershipFlipped B v)
      (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
      (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
    ∧
    (0 : ZMod v) ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
      (pdsMembershipFlipped B v)
      (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
      (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
    ∧
    (2 : ZMod v) ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
      (pdsMembershipFlipped B v)
      (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
      (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3) := by
  classical
  -- use the “double witness” lemma four times with the obvious witnesses
  have h_abs_neg4 :
      (-4 : ZMod v) ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
        (pdsMembershipFlipped B v)
        (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
        (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3) :=
    mem_polarity_absolutePoints_pdsNegPolarity_of_exists_coe_eq_double
      (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3 (x := (-4 : ZMod v))
      ⟨(-8 : ℤ), hneg8, by norm_num⟩

  have h_abs_neg3 :
      (-3 : ZMod v) ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
        (pdsMembershipFlipped B v)
        (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
        (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3) :=
    mem_polarity_absolutePoints_pdsNegPolarity_of_exists_coe_eq_double
      (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3 (x := (-3 : ZMod v))
      ⟨(-6 : ℤ), hneg6, by norm_num⟩

  have h_abs_0 :
      (0 : ZMod v) ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
        (pdsMembershipFlipped B v)
        (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
        (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3) :=
    mem_polarity_absolutePoints_pdsNegPolarity_of_exists_coe_eq_double
      (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3 (x := (0 : ZMod v))
      ⟨(0 : ℤ), h0, by norm_num⟩

  have h_abs_2 :
      (2 : ZMod v) ∈ @polarity_absolutePoints (ZMod v) (ZMod v)
        (pdsMembershipFlipped B v)
        (pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3)
        (pdsNegPolarity (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3) :=
    mem_polarity_absolutePoints_pdsNegPolarity_of_exists_coe_eq_double
      (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3 (x := (2 : ZMod v))
      ⟨(4 : ℤ), h4, by norm_num⟩

  exact ⟨h_abs_neg4, h_abs_neg3, h_abs_0, h_abs_2⟩

/-- If `0, 1, 4 ∈ B`, then `-4, -3, 0 : ZMod v` all lie on the line `pdsLine B v (-4)`. -/
lemma neg4_neg3_0_mem_pdsLine_neg4_of_mem
    {B : Set ℤ} {v : ℕ}
    (h0 : (0 : ℤ) ∈ B) (h1 : (1 : ℤ) ∈ B) (h4 : (4 : ℤ) ∈ B) :
    (-4 : ZMod v) ∈ pdsLine B v (-4)
    ∧ (-3 : ZMod v) ∈ pdsLine B v (-4)
    ∧ (0 : ZMod v) ∈ pdsLine B v (-4) := by
  classical
  -- Using the difference characterization: s ∈ line(-4) ↔ ∃ b∈B, s - (-4) = b (in ZMod v).

  -- s = -4, choose b = 0
  have h_neg4 :
      (-4 : ZMod v) ∈ pdsLine B v (-4) :=
    (mem_pdsLine_iff_sub_coe_mem B v (-4) (-4)).mpr
      ⟨(0 : ℤ), h0, by simp⟩

  -- s = -3, choose b = 1
  have h_neg3 :
      (-3 : ZMod v) ∈ pdsLine B v (-4) :=
    (mem_pdsLine_iff_sub_coe_mem B v (-3) (-4)).mpr
      ⟨(1 : ℤ), h1, by
        -- goal: (-3 : ZMod v) - (-4) = (1 : ZMod v)
        have : ((-3 : ZMod v) + 4) = (1 : ZMod v) := by ring
        simpa [sub_eq_add_neg] using this
      ⟩

  -- s = 0, choose b = 4
  have h_zero :
      (0 : ZMod v) ∈ pdsLine B v (-4) :=
    (mem_pdsLine_iff_sub_coe_mem B v (0 : ZMod v) (-4)).mpr
      ⟨(4 : ℤ), h4, by simp⟩

  exact ⟨h_neg4, h_neg3, h_zero⟩

/-- General step: if `s ∈ pdsLine B v t`, then `(s - t) ∈ pdsLine B v 0`. -/
lemma mem_line_t_imp_mem_line_zero
    {B : Set ℤ} {v : ℕ} {s t : ZMod v}
    (h : s ∈ pdsLine B v t) :
    (s - t) ∈ pdsLine B v 0 := by
  classical
  rcases (mem_pdsLine_iff_sub_coe_mem B v s t).mp h with ⟨b, hbB, hs⟩
  -- We already have `(s - t) = (b : ZMod v)`. Use the characterization at `0`.
  exact (mem_pdsLine_iff_sub_coe_mem B v (s - t) 0).mpr
    ⟨b, hbB, by simpa [sub_eq_add_neg] using hs⟩

/-- Special case: if `2 ∈ pdsLine B v (-4)`, then `6 ∈ pdsLine B v 0`. -/
lemma two_on_line_neg4_implies_six_on_line_zero
    {B : Set ℤ} {v : ℕ}
    (h : (2 : ZMod v) ∈ pdsLine B v (-4)) :
    (6 : ZMod v) ∈ pdsLine B v 0 := by
  classical
  -- Step 1: move from line `-4` to line `0` with `s - t`
  have h0 : (2 : ZMod v) - (-4) ∈ pdsLine B v 0 :=
    mem_line_t_imp_mem_line_zero (B := B) (v := v) (s := (2 : ZMod v)) (t := (-4)) h
  -- Turn `s - t` into `s + 4` under membership
  have h0' : ((2 : ZMod v) + 4) ∈ pdsLine B v 0 := by
    simpa [sub_eq_add_neg] using h0
  -- Step 2: `2 + 4 = 6` in `ZMod v`
  have h6 : ((2 : ZMod v) + 4) = (6 : ZMod v) := by
    ring
  -- Rewriting the point finishes it
  simpa [h6] using h0'

/-- If `-6, 0 ∈ B` and `6` is *represented* by some `b ∈ B` (i.e. `(6 : ZMod v) = (b : ZMod v)`),
then `B` cannot be a perfect difference set modulo `v`. -/
lemma not_pds_of_mem_neg6_0_and_rep6
    {B : Set ℤ} {v : ℕ} [NeZero v]
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hneg6 : (-6 : ℤ) ∈ B) (h0 : (0 : ℤ) ∈ B)
    (hrep6 : ∃ b ∈ B, (6 : ZMod v) = (b : ZMod v)) :
    False := by
  classical
  -- Two off-diagonal pairs we want to compare: (0,-6) and (b,0).
  have hA : ((0 : ℤ), (-6 : ℤ)) ∈ B.offDiag := ⟨h0, hneg6, by decide⟩

  -- The PDS difference map used in the definition
  let g : ℤ × ℤ → ZMod v := fun p => ( (p.1 : ZMod v) - (p.2 : ZMod v) )

  rcases hrep6 with ⟨b, hbB, h6b⟩
  by_cases hb0 : b = 0
  · -- Case 1: the representative is `b = 0`, so `(6 : ZMod v) = 0`.
    -- Then `g (0,-6) = 0`, but the codomain of the PDS map excludes `0` — contradiction.
    have himg0 : g (0, -6) = 0 := by
      -- g(0,-6) = 0 - (-6) = 6; and (6 : ZMod v) = 0 by h6b and hb0
      have : ((6 : ℤ) : ZMod v) = (0 : ZMod v) := by simpa [hb0] using h6b
      simpa [g, sub_eq_add_neg] using this
    -- From `BijOn`, the map sends `B.offDiag` into `{x | x ≠ 0}`
    have hmaps : Set.MapsTo g B.offDiag {x | x ≠ 0} := hPDS.mapsTo
    have : g (0, -6) ∈ {x : ZMod v | x ≠ 0} := hmaps hA
    -- But its value is 0, contradiction.
    simp [himg0] at this

  · -- Case 2: the representative `b` is nonzero, so `(b,0) ∈ B.offDiag`.
    have hB : (b, 0) ∈ B.offDiag := ⟨hbB, h0, by simp [hb0]⟩
    -- Their images under `g` coincide: g(0,-6) = 6 and g(b,0) = b, and (6 : ZMod v) = (b : ZMod v).
    have himg_eq : g (0, -6) = g (b, 0) := by
      unfold g
      -- 0 - (-6) = 6 ; b - 0 = b
      simpa [sub_eq_add_neg] using h6b
    -- Injectivity on `B.offDiag` (from the PDS BijOn) gives equality of the pairs
    have hEQ : (0, -6) = (b, 0) := hPDS.injOn hA hB himg_eq
    -- Compare second coordinates: `-6 = 0`, absurd
    have : (-6 : ℤ) = 0 := congrArg Prod.snd hEQ
    norm_num at this

/-- In the PDS geometry from `B ⊆ ℤ` modulo `v`, if
- `IsPerfectDifferenceSetModulo B v`,
- `#B = q + 1` with `3 ≤ q + 1`,
- `q` is odd`,
- and `-8, -6, 0, 1, 4 ∈ B`,

then among the residues `-4, -3, 0 : ZMod v` at least two are equal
(so they cannot be three *distinct* absolute points on the same line). -/
lemma two_of_neg4_neg3_0_equal_mod_v_of_mem_neg8_neg6_0_1_4
    {B : Set ℤ} {v q : ℕ} [NeZero v]
    (hv3 : 3 ≤ v)
    (hPDS : IsPerfectDifferenceSetModulo B v)
    (hfin : B.Finite)
    (hcard : B.ncard = q + 1)
    (hq3 : 3 ≤ q + 1)
    (hq_odd : q % 2 = 1)
    (hneg8 : (-8 : ℤ) ∈ B)
    (hneg6 : (-6 : ℤ) ∈ B)
    (h0 : (0 : ℤ) ∈ B)
    (h1 : (1 : ℤ) ∈ B)
    (h4 : (4 : ℤ) ∈ B) :
    (-4 : ZMod v) = (-3 : ZMod v)
    ∨ (-4 : ZMod v) = (0 : ZMod v)
    ∨ (-3 : ZMod v) = (0 : ZMod v) := by
  classical
  -- Put the PDS incidence and projective plane instances in scope.
  letI : Membership (ZMod v) (ZMod v) := pdsMembershipFlipped B v
  letI : Configuration.ProjectivePlane (ZMod v) (ZMod v) :=
    pdsProjectivePlane (B := B) (v := v) (q := q) hv3 hPDS hfin hcard hq3

  -- `v` is odd from the PDS size relation.
  have hodd : v % 2 = 1 :=
    IsPerfectDifferenceSetModulo.mod_two_eq_one (B := B) (v := v) (q := q)
      hPDS hfin hcard

  -- The number of absolute points for the negation polarity is `q + 1`.
  have hAbsPtsCard :
      (polarity_absolutePoints
        (pdsNegPolarity (B := B) (v := v) (q := q)
            hv3 hPDS hfin hcard hq3)).ncard
      = q + 1 :=
    ncard_absolutePoints_pdsNegPolarity
      (B := B) (v := v) (q := q) hv3 hodd hPDS hfin hcard hq3

  -- From `-8, -6, 0 ∈ B`, we get that `-4, -3, 0` are absolute points.
  rcases
    abs_neg4_neg3_0_2_of_mem_neg8_neg6_0_4
      (B := B) (v := v) (q := q)
      hv3 hPDS hfin hcard hq3 hneg8 hneg6 h0 h4
    with ⟨hAbs_neg4, hAbs_neg3, hAbs_0, _hAbs_2⟩

  -- From `0, 1, 4 ∈ B`, we get that `-4, -3, 0` lie on the line `pdsLine B v (-4)`.
  rcases
    neg4_neg3_0_mem_pdsLine_neg4_of_mem
      (B := B) (v := v) h0 h1 h4
    with ⟨hℓ_neg4, hℓ_neg3, hℓ_0⟩

  -- The projective plane has order `q`.
  have horder :
      Configuration.ProjectivePlane.order (ZMod v) (ZMod v) = q :=
    pdsProjectivePlane_order_eq (B := B) (v := v) (q := q)
      hv3 hPDS hfin hcard hq3

  -- Apply the “no three distinct absolute points on one line (odd order)” lemma.
  have :=
    no_three_distinct_absPoints_on_a_line_of_order_odd
      (P := ZMod v) (L := ZMod v)
      (C := pdsNegPolarity (B := B) (v := v) (q := q)
              hv3 hPDS hfin hcard hq3)
      (q := q)
      horder hq_odd hAbsPtsCard
      (-4 : ZMod v)
      (a := (-4 : ZMod v))
      (b := (-3 : ZMod v))
      (c := (0 : ZMod v))
      hAbs_neg4 hAbs_neg3 hAbs_0
      hℓ_neg4 hℓ_neg3 hℓ_0

  -- That lemma yields exactly the desired disjunction.
  exact this

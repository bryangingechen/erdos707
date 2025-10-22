import Mathlib.Order.CompletePartialOrder
import Erdos707.«05-CardinalityEven»

/- Done with even cardinality involution stuff and back to our
regularly-scheduled programming. -/

/-- Absolute points lying on a given line `ℓ`. -/
def absOnLine
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    (C : Polarity P L) (ℓ : L) : Set P :=
  {p | p ∈ ℓ ∧ p ∈ polarity_absolutePoints C}

/-- Non-absolute points on a fixed line `ℓ`. -/
def nonAbsOn
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    (C : Polarity P L) (ℓ : L) : Set P :=
  {p | p ∈ ℓ ∧ p ∉ C.φ p}

/-- The unique intersection of two distinct lines. -/
private noncomputable
def meet
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    (ℓ m : L) (h : ℓ ≠ m) : P :=
  -- choose from the `∃`-part of the `∃!`:
  Classical.choose
    (Configuration.HasPoints.existsUnique_point (P:=P) (L:=L) ℓ m h).exists

/-- Spec for `meet`: it lies on both lines, and it is the unique such point. -/
private lemma meet_spec
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    (ℓ m : L) (h : ℓ ≠ m) :
    (meet ℓ m h) ∈ ℓ ∧ (meet ℓ m h) ∈ m ∧
      ∀ q : P, q ∈ ℓ → q ∈ m → q = meet ℓ m h := by
  classical
  -- shorthand for the `∃!` package
  set E := Configuration.HasPoints.existsUnique_point (P:=P) (L:=L) ℓ m h
  -- the chosen point
  let q : P := Classical.choose E.exists
  -- its incidence facts come from `choose_spec`
  have hq : q ∈ ℓ ∧ q ∈ m := Classical.choose_spec E.exists
  rcases hq with ⟨hqℓ, hqm⟩
  -- uniqueness: any other point in both lines must equal `q`
  have huniq :
      ∀ r : P, r ∈ ℓ → r ∈ m → r = q := by
    intro r hrℓ hrm
    -- NOTE: supply the *proofs* of membership, not `r` and `q` themselves
    exact E.unique ⟨hrℓ, hrm⟩ ⟨hqℓ, hqm⟩
  -- repackage in terms of `meet`
  simpa [meet, E] using And.intro hqℓ (And.intro hqm huniq)

/-- The partner of a non-absolute point `p ∈ ℓ`: the unique point of `ℓ ∩ C.φ p`. -/
noncomputable def mate
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    (C : Polarity P L) (ℓ : L)
    (p : P) (hpℓ : p ∈ ℓ) (hpNon : p ∉ C.φ p) : P :=
by
  -- key: if `ℓ = C.φ p` then from `hpℓ` we get `p ∈ C.φ p`, contradicting `hpNon`
  have hneq : ℓ ≠ C.φ p := by
    intro h
    exact hpNon (by simpa [h] using hpℓ)
  exact meet ℓ (C.φ p) hneq

lemma mate_mem
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    (C : Polarity P L) (ℓ : L)
    {p} (hpℓ : p ∈ ℓ) (hpNon : p ∉ C.φ p) :
    mate C ℓ p hpℓ hpNon ∈ ℓ ∧ mate C ℓ p hpℓ hpNon ∈ C.φ p := by
  classical
  -- same `hneq` as above
  have hneq : ℓ ≠ C.φ p := by
    intro h
    exact hpNon (by simpa [h] using hpℓ)
  -- now use the spec of `meet`
  rcases meet_spec ℓ (C.φ p) hneq with ⟨hℓ', hm, _⟩
  -- and unfold `mate` (which was defined with this very `hneq`)
  simpa [mate, hneq] using And.intro hℓ' hm

/-- If the line `ℓ` is **not** absolute, `mate` is a fixed-point-free **involution**
on the non-absolute points of `ℓ`. -/
lemma mate_involutive_and_derangement
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    (C : Polarity P L) (ℓ : L)
    (hℓ_nonabs : ℓ ∉ polarity_absoluteLines C) :
    let S := {p : P // p ∈ nonAbsOn C ℓ}
    ∃ f : S → S,
      (∀ x, f (f x) = x) ∧ (∀ x, f x ≠ x) := by
  classical
  let S := {p : P // p ∈ nonAbsOn C ℓ}

  -- pairing map: p ↦ the unique point of ℓ ∩ φ p
  let f : S → S := fun x =>
    let p    : P := x.1
    let hpℓ  : p ∈ ℓ := x.2.1
    let hpNA : p ∉ C.φ p := x.2.2
    let q : P := mate C ℓ p hpℓ hpNA
    have hqℓ  : q ∈ ℓ     := (mate_mem C ℓ hpℓ hpNA).1
    have hqφp : q ∈ C.φ p := (mate_mem C ℓ hpℓ hpNA).2
    -- q is non-absolute; otherwise ℓ would be absolute
    have hqNA : q ∉ C.φ q := by
      intro hAbs
      -- from q ∈ φ p move across the polarity: p ∈ φ q
      have p_in_phi_q : p ∈ C.φ q := by
        have := (C.preserves_incidence q (C.φ p)).1 hqφp
        simpa using this
      -- p ≠ q because p ∉ φ p but q ∈ φ p
      have hpq : p ≠ q := by
        intro h
        have : p ∈ C.φ p := by simpa [h] using hqφp
        exact hpNA this
      -- the unique line through p and q is both ℓ and φ q
      obtain ⟨m, hm, huniq⟩ :=
        Configuration.HasLines.existsUnique_line (P:=P) (L:=L) p q hpq
      have hℓ_eq_m  : ℓ     = m := huniq _ ⟨hpℓ,  hqℓ⟩
      have hφq_eq_m : C.φ q = m := huniq _ ⟨p_in_phi_q, hAbs⟩
      -- the pole lies on φ q (from q ∈ ℓ); rewrite to conclude it lies on ℓ
      have pole_on_φq : C.φ.symm ℓ ∈ C.φ q := (C.preserves_incidence q ℓ).1 hqℓ
      have : C.φ.symm ℓ ∈ ℓ := by simpa [hℓ_eq_m, hφq_eq_m] using pole_on_φq
      exact hℓ_nonabs this
    ⟨q, And.intro hqℓ hqNA⟩

  refine ⟨f, ?hinv, ?hfix⟩

  -- involution: f (f x) = x
  · intro x
    rcases x with ⟨p, hp⟩
    rcases hp with ⟨hpℓ, hpNA⟩
    -- abbreviations
    let q : P := mate C ℓ p hpℓ hpNA
    have hqℓ  : q ∈ ℓ     := (mate_mem C ℓ hpℓ hpNA).1
    have hqφp : q ∈ C.φ p := (mate_mem C ℓ hpℓ hpNA).2
    -- q is non-absolute (same argument as above)
    have hqNA : q ∉ C.φ q := by
      intro hAbs
      have p_in_phi_q : p ∈ C.φ q := by
        have := (C.preserves_incidence q (C.φ p)).1 hqφp
        simpa using this
      have hpq : p ≠ q := by
        intro h
        have : p ∈ C.φ p := by simpa [h] using hqφp
        exact hpNA this
      obtain ⟨m, hm, huniq⟩ :=
        Configuration.HasLines.existsUnique_line (P:=P) (L:=L) p q hpq
      have hℓ_eq_m  : ℓ     = m := huniq _ ⟨hpℓ,  hqℓ⟩
      have hφq_eq_m : C.φ q = m := huniq _ ⟨p_in_phi_q, hAbs⟩
      have pole_on_φq : C.φ.symm ℓ ∈ C.φ q := (C.preserves_incidence q ℓ).1 hqℓ
      have : C.φ.symm ℓ ∈ ℓ := by simpa [hℓ_eq_m, hφq_eq_m] using pole_on_φq
      exact hℓ_nonabs this
    -- show mate q = p using uniqueness of the intersection ℓ ∩ φ q
    have p_in_phi_q : p ∈ C.φ q := by
      have := (C.preserves_incidence q (C.φ p)).1 hqφp
      simpa using this
    have hneq : ℓ ≠ C.φ q := by
      intro h
      have : C.φ.symm ℓ ∈ ℓ := by
        have := (C.preserves_incidence q ℓ).1 hqℓ
        simpa [h] using this
      exact hℓ_nonabs this
    have mate_q_eq_p : mate C ℓ q hqℓ hqNA = p := by
      rcases meet_spec ℓ (C.φ q) hneq with ⟨_, _, huniqPt⟩
      -- `huniqPt p hpℓ p_in_phi_q : p = meet …`
      simpa [mate, hneq] using (huniqPt p hpℓ p_in_phi_q).symm
    -- conclude `f (f x) = x` by value extensionality on the subtype
    apply Subtype.ext
    -- unfold both f-applications to compare values
    simp [f, q, mate_q_eq_p]

  -- derangement: f x ≠ x
  · intro x
    rcases x with ⟨p, hp⟩
    rcases hp with ⟨hpℓ, hpNA⟩
    let q : P := mate C ℓ p hpℓ hpNA
    have hqφp : q ∈ C.φ p := (mate_mem C ℓ hpℓ hpNA).2
    intro hEq
    -- compare values and rewrite the membership
    have hval : q = p := congrArg Subtype.val hEq
    have : p ∈ C.φ p := by simpa [q, hval] using hqφp
    exact hpNA this

/-- **Parity on a non-absolute line (finite-order plane).**
[A lemma in Baer.]
Assuming the projective plane has a (finite) order (i.e. the usual finite-plane setup that
provides `ProjectivePlane.order P L`), if `ℓ` is not absolute then the set of
non-absolute points on `ℓ` has even cardinality. -/
lemma even_ncard_nonAbsOn_of_order
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Finite P] [Finite L]
    (C : Polarity P L) (ℓ : L)
    (hℓ_nonabs : ℓ ∉ polarity_absoluteLines C) :
    Even ((nonAbsOn C ℓ).ncard) := by
  classical
  -- Materialize Fintype instances from `Finite`
  let _ := Fintype.ofFinite P
  let S := {p : P // p ∈ nonAbsOn C ℓ}

  -- mate gives a fixed-point-free involution on S
  obtain ⟨f, hinv, hfix⟩ :=
    mate_involutive_and_derangement (C := C) (ℓ := ℓ) hℓ_nonabs

  -- parity modulo 2 from the C2 lemma
  have hmod : Fintype.card S ≡ 0 [MOD 2] :=
    c2_card_modEq_zero_of_no_pointwise_fixes (S := S) f hinv hfix

  -- turn mod ≡ 0 into Even by unfolding definitions (avoid name-sensitive lemmas)
  have hEvenS : Even (Fintype.card S) := by
    -- `a ≡ 0 [MOD 2]` implies `2 ∣ a`
    rcases (Nat.modEq_zero_iff_dvd.mp hmod) with ⟨k, hk⟩
    -- Even n := ∃ k, n = k + k
    exact ⟨k, by simpa [Nat.two_mul] using hk⟩

  -- identify ncard of the set with the card of its subtype
  have hcard : (nonAbsOn C ℓ).ncard = Fintype.card S := by
    classical
    -- card of the subtype via a filter on univ
    have hSub :
        Fintype.card S
          = (Finset.filter (fun x : P => x ∈ nonAbsOn C ℓ) (Finset.univ : Finset P)).card :=
      Fintype.card_subtype (p := nonAbsOn C ℓ)
    -- ncard of the set via its toFinset, then identify that to a filtered-univ
    have hToFin :
        (nonAbsOn C ℓ).toFinset
          = Finset.filter (fun x : P => x ∈ nonAbsOn C ℓ) (Finset.univ : Finset P) := by
      ext x; by_cases hx : x ∈ nonAbsOn C ℓ
      · simp [Set.mem_toFinset, hx]
      · simp [Set.mem_toFinset, hx]
    have hNcard :
        (nonAbsOn C ℓ).ncard
          = (Finset.filter (fun x : P => x ∈ nonAbsOn C ℓ) (Finset.univ : Finset P)).card := by
      simpa [hToFin] using (Set.ncard_eq_toFinset_card (s := nonAbsOn C ℓ))
    -- tie the two equalities together
    exact hNcard.trans hSub.symm

  simpa [hcard] using hEvenS

lemma ncard_nonAbsOn_mod2_zero_of_order
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] [Fintype L]
    (C : Polarity P L) (ℓ : L)
    (hℓ_nonabs : ℓ ∉ polarity_absoluteLines C) :
    (nonAbsOn C ℓ).ncard % 2 = 0 := by
  classical
  -- subtype of non-absolute points on ℓ
  let S := {p : P // p ∈ nonAbsOn C ℓ}

  -- fixed-point-free involution on S from `mate`
  obtain ⟨f, hinv, hfix⟩ :=
    mate_involutive_and_derangement (C := C) (ℓ := ℓ) hℓ_nonabs

  -- parity modulo 2 for the subtype
  have hmod : Fintype.card S ≡ 0 [MOD 2] :=
    c2_card_modEq_zero_of_no_pointwise_fixes (S := S) f hinv hfix

  -- identify `ncard` with `Fintype.card` of the subtype
  have hcard : (nonAbsOn C ℓ).ncard = Fintype.card S := by
    -- both sides become the same filtered `univ` card
    have hSub :
        Fintype.card S
          = (Finset.filter (fun x : P => x ∈ nonAbsOn C ℓ) (Finset.univ : Finset P)).card :=
      Fintype.card_subtype (p := nonAbsOn C ℓ)
    have hToFin :
        (nonAbsOn C ℓ).toFinset
          = Finset.filter (fun x : P => x ∈ nonAbsOn C ℓ) (Finset.univ : Finset P) := by
      ext x; by_cases hx : x ∈ nonAbsOn C ℓ
      · simp [Set.mem_toFinset, hx]
      · simp [Set.mem_toFinset, hx]
    have hNcard :
        (nonAbsOn C ℓ).ncard
          = (Finset.filter (fun x : P => x ∈ nonAbsOn C ℓ) (Finset.univ : Finset P)).card := by
      simpa [hToFin] using (Set.ncard_eq_toFinset_card (s := nonAbsOn C ℓ))
    exact hNcard.trans hSub.symm

  -- from `a ≡ 0 [MOD 2]` we get `a % 2 = 0`; unfold `Nat.ModEq`
  have : (Fintype.card S) % 2 = 0 := by
    simpa [Nat.ModEq, Nat.zero_mod] using hmod

  -- rewrite back to `ncard`
  simpa [hcard] using this

/-- If the order `q` is even (i.e. `q % 2 = 0`), then **every** line carries an odd number
of absolute points (i.e. the remainder mod 2 is `1`). -/
lemma absOnLine_ncard_mod2_eq_one_of_order_even
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] [Fintype L]
    (C : Polarity P L)
    (hq_even : Configuration.ProjectivePlane.order P L % 2 = 0)
    (ℓ : L) :
    (absOnLine C ℓ).ncard % 2 = 1 := by
  classical
  set q := Configuration.ProjectivePlane.order P L with hqdef

  have h_total :
      ({p : P | p ∈ ℓ}).ncard = q + 1 := by
    classical
    simpa [Set.ncard_subtype, hqdef]
      using Configuration.ProjectivePlane.pointCount_eq (P:=P) (l:=ℓ)

  -- You already have: q := ProjectivePlane.order P L
  have hq0 : q % 2 = 0 := by simpa [hqdef] using hq_even

  -- compute (q + 1) % 2 from q % 2 = 0
  have hq1 : (q + 1) % 2 = 1 := by
    calc
      (q + 1) % 2
          = ((q % 2) + (1 % 2)) % 2 := by
              -- (a + b) % 2 = ((a % 2) + (b % 2)) % 2
              simp [Nat.add_mod]
      _   = (0 + 1) % 2 := by simp [hq0]
      _   = 1 := by decide   -- or: by simp

  -- split cases: absolute vs non-absolute line
  by_cases hℓ_abs : ℓ ∈ polarity_absoluteLines C
  · -- absolute line ⇒ exactly one absolute point
    rcases polarity_absLine_unique_absPoint C ℓ hℓ_abs with ⟨p, hp, huniq⟩
    have hsingle : absOnLine C ℓ = {p} := by
      ext x; constructor
      · intro hx
        have hx' : x = p := huniq x ⟨hx.1, hx.2⟩
        simp [hx']
      · intro hx; rcases hx with rfl; simpa using hp
    -- ncard {p} = 1, so remainder mod 2 is 1
    simp [hsingle]

  · -- non-absolute line: partition points on ℓ into absolute vs non-absolute
    have h_nonabs_mod0 : (nonAbsOn C ℓ).ncard % 2 = 0 :=
      ncard_nonAbsOn_mod2_zero_of_order (P:=P) (L:=L) C ℓ hℓ_abs

    have hdisj : Disjoint (absOnLine C ℓ) (nonAbsOn C ℓ) := by
      refine Set.disjoint_left.mpr ?_
      intro p hpabs hpnon; exact hpnon.2 hpabs.2

    have hcover :
        (absOnLine C ℓ) ∪ (nonAbsOn C ℓ) = {p : P | p ∈ ℓ} := by
      ext p; constructor
      · intro hp; rcases hp with hp | hp <;> exact hp.1
      · intro hpℓ
        by_cases hpabs : p ∈ C.φ p
        · exact Or.inl ⟨hpℓ, hpabs⟩
        · exact Or.inr ⟨hpℓ, hpabs⟩

    -- additivity of `ncard` on a disjoint union
    have hsum :
        (absOnLine C ℓ).ncard + (nonAbsOn C ℓ).ncard
          = ({p : P | p ∈ ℓ}).ncard := by
      -- via `ncard_union_add_ncard_inter` and disjointness
      have hU :=
        Set.ncard_union_add_ncard_inter (absOnLine C ℓ) (nonAbsOn C ℓ)
      have hinter_zero :
          ((absOnLine C ℓ) ∩ (nonAbsOn C ℓ)).ncard = 0 := by
        have : (absOnLine C ℓ ∩ nonAbsOn C ℓ) = (∅ : Set P) := by
          ext p; constructor
          · intro hp; exact (hdisj.le_bot hp).elim
          · intro hp; simp at hp
        simp [this]
      have : (absOnLine C ℓ).ncard + (nonAbsOn C ℓ).ncard
            = ((absOnLine C ℓ) ∪ (nonAbsOn C ℓ)).ncard := by
        -- from `(s ∪ t).ncard + (s ∩ t).ncard = s.ncard + t.ncard`
        -- rearrange and use `hinter_zero`
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, hinter_zero] using hU.symm
      simpa [hcover] using this

    -- take mod 2 on both sides and simplify
    have hsum_mod :
        ((absOnLine C ℓ).ncard + (nonAbsOn C ℓ).ncard) % 2
          = ((q + 1) % 2) := by
      simpa [h_total] using congrArg (fun n : ℕ => n % 2) hsum

    -- LHS: (a + b) % 2 = ((a % 2) + (b % 2)) % 2
    have : (absOnLine C ℓ).ncard % 2 = 1 := by
      -- rewrite with `Nat.add_mod`, then plug in `h_nonabs_mod0` and `hq1`
      have := hsum_mod
      -- replace RHS by `1`
      have : ((absOnLine C ℓ).ncard + (nonAbsOn C ℓ).ncard) % 2 = 1 := by
        simpa [hq1]
          using this
      -- expand LHS modulo and simplify
      -- ((a%2) + (b%2)) % 2 = 1, with b%2 = 0 ⇒ (a%2) % 2 = 1 ⇒ a%2 = 1
      have := by
        simpa [Nat.add_mod, h_nonabs_mod0] using this
      -- now we have `((absOnLine C ℓ).ncard % 2) % 2 = 1`
      -- but `n % 2 < 2`, so `(n % 2) % 2 = n % 2`
      have hlt : (absOnLine C ℓ).ncard % 2 < 2 := Nat.mod_lt _ (by decide)
      simpa [Nat.mod_eq_of_lt hlt] using this
    exact this

/-- If the order `q` of a finite projective plane is odd (i.e. `q % 2 = 1`), then
a line is absolute **iff** it carries exactly one absolute point. -/
lemma absLine_iff_one_absPoint_of_order_odd
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] [Fintype L]
    (C : Polarity P L)
    (hq_odd : Configuration.ProjectivePlane.order P L % 2 = 1)
    (ℓ : L) :
    ℓ ∈ polarity_absoluteLines C ↔ (absOnLine C ℓ).ncard = 1 := by
  classical
  set q := Configuration.ProjectivePlane.order P L with hqdef

  -- Total points on a line: q + 1
  have h_total :
      ({p : P | p ∈ ℓ}).ncard = q + 1 := by
    simpa [Set.ncard_subtype, hqdef]
      using Configuration.ProjectivePlane.pointCount_eq (P:=P) (l:=ℓ)

  -- From q odd: (q + 1) is even ⇒ (q + 1) % 2 = 0
  have hq0 : (q + 1) % 2 = 0 := by
    have : q % 2 = 1 := by simpa [hqdef] using hq_odd
    calc
      (q + 1) % 2
          = ((q % 2) + (1 % 2)) % 2 := by
              simp [Nat.add_mod]
      _   = (1 + 1) % 2 := by simp [this]
      _   = 0 := by decide

  constructor
  · -- (→) absolute ⇒ exactly one absolute point
    intro hℓ_abs
    obtain ⟨p, hp, huniq⟩ := polarity_absLine_unique_absPoint C ℓ hℓ_abs
    have hsingle : absOnLine C ℓ = {p} := by
      ext x; constructor
      · intro hx
        have hx' : x = p := huniq x ⟨hx.1, hx.2⟩
        simp [hx']
      · intro hx; rcases hx with rfl; exact hp
    simp [hsingle]

  · -- (←) if exactly one absolute point lies on ℓ, then ℓ is absolute
    intro hcount
    by_contra hℓ_nonabs
    -- Non-absolute points on ℓ are even (mod 2 = 0)
    have h_nonabs_mod0 : (nonAbsOn C ℓ).ncard % 2 = 0 :=
      ncard_nonAbsOn_mod2_zero_of_order (P:=P) (L:=L) C ℓ hℓ_nonabs

    -- Partition points on ℓ into absolute vs non-absolute
    have hdisj : Disjoint (absOnLine C ℓ) (nonAbsOn C ℓ) := by
      refine Set.disjoint_left.mpr ?_
      intro p hpabs hpnon; exact hpnon.2 hpabs.2

    have hcover :
        (absOnLine C ℓ) ∪ (nonAbsOn C ℓ) = {p : P | p ∈ ℓ} := by
      ext p; constructor
      · intro hp; rcases hp with hp | hp <;> exact hp.1
      · intro hpℓ
        by_cases hpabs : p ∈ C.φ p
        · exact Or.inl ⟨hpℓ, hpabs⟩
        · exact Or.inr ⟨hpℓ, hpabs⟩

    -- Additivity of `ncard` on disjoint union
    have hsum :
        (absOnLine C ℓ).ncard + (nonAbsOn C ℓ).ncard
          = ({p : P | p ∈ ℓ}).ncard := by
      have hU :=
        Set.ncard_union_add_ncard_inter (absOnLine C ℓ) (nonAbsOn C ℓ)
      have hinter_zero :
          ((absOnLine C ℓ) ∩ (nonAbsOn C ℓ)).ncard = 0 := by
        have : (absOnLine C ℓ ∩ nonAbsOn C ℓ) = (∅ : Set P) := by
          ext p; constructor
          · intro hp; exact (hdisj.le_bot hp).elim
          · intro hp; simp at hp
        simp [this]
      have : (absOnLine C ℓ).ncard + (nonAbsOn C ℓ).ncard
            = ((absOnLine C ℓ) ∪ (nonAbsOn C ℓ)).ncard := by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, hinter_zero] using hU.symm
      simpa [hcover] using this

    -- Take mod 2 on both sides; RHS is 0 by `hq0`
    have hsum_mod :
        ((absOnLine C ℓ).ncard + (nonAbsOn C ℓ).ncard) % 2 = 0 := by
      simpa [h_total, hq0] using congrArg (fun n : ℕ => n % 2) hsum

    -- LHS modulo 2 computed from the two parts
    have labs_mod : (absOnLine C ℓ).ncard % 2 = 1 := by simp [hcount]
    have hLHS1 :
        ((absOnLine C ℓ).ncard + (nonAbsOn C ℓ).ncard) % 2 = 1 := by
      simp [Nat.add_mod, labs_mod, h_nonabs_mod0]

    -- Contradiction: 1 = 0
    have h10 : (1 : ℕ) = 0 := by simp [hLHS1]
      at hsum_mod
    have ne10 : (1 : ℕ) ≠ 0 := by decide
    exact ne10 h10

/-- If the order is odd, `p` is an absolute point, `ℓ = C.φ p` is its absolute line,
and `m ≠ ℓ` is another line through `p`, then `m` is not absolute. -/
lemma nonAbs_of_absPoint_other_line
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Fintype L]
    (C : Polarity P L)
    {p : P} (hp : p ∈ polarity_absolutePoints C)
    {ℓ m : L} (hℓ : ℓ = C.φ p) (hp_mem_m : p ∈ m) (hm_ne : m ≠ ℓ) :
    m ∉ polarity_absoluteLines C := by
  classical
  -- Suppose, for contradiction, that `m` is absolute.
  intro h_abs_m

  -- Let p' be the point `C.φ.symm m`. Since `m` is absolute, p' ∈ m.
  set p' : P := C.φ.symm m
  have hp'_mem_m : p' ∈ m := by
    -- `m` absolute means `C.φ.symm m ∈ m`.
    simpa [polarity_absoluteLines, p'] using h_abs_m

  -- From incidence preservation, `p ∈ m` implies `p' ∈ C.φ p`.
  have hp'_mem_phi_p : p' ∈ C.φ p := by
    -- `C.preserves_incidence p m : p ∈ m ↔ C.φ.symm m ∈ C.φ p`
    have h := (C.preserves_incidence p m).mp hp_mem_m
    simpa [p'] using h

  -- Since `p` is an absolute point, `p ∈ C.φ p`.
  have hp_mem_phi_p : p ∈ C.φ p := by
    -- `hp : p ∈ polarity_absolutePoints C` is definitionally `p ∈ C.φ p`.
    simpa [polarity_absolutePoints] using hp

  -- If `p' = p` then applying `C.φ` gives `m = C.φ p`, contradicting `hm_ne`.
  have hp'nep : p' ≠ p := by
    intro h
    apply hm_ne
    -- Apply `C.φ` to `p' = p`, then identify `C.φ p' = m`.
    have : m = C.φ p := by
      -- `congrArg C.φ h : C.φ p' = C.φ p`
      -- Rewrite `C.φ p'` as `m` using `p' := C.φ.symm m`.
      simpa [p', Equiv.apply_symm_apply] using congrArg C.φ h
    -- Now `m = C.φ p`, hence `m = ℓ` by `hℓ : ℓ = C.φ p`.
    simpa [hℓ] using this

  -- Uniqueness of the line through two distinct points in a projective plane:
  -- both `m` and `C.φ p` contain `p` and `p'`, hence they are equal.
  have hm_eq_phi_p : m = C.φ p := by
    classical
    -- `eq_or_eq` : (p ∈ m) → (p' ∈ m) → (p ∈ C.φ p) → (p' ∈ C.φ p) →
    --              p = p' ∨ m = C.φ p
    have h :=
      (Configuration.Nondegenerate.eq_or_eq
        (P := P) (L := L)
        (p₁ := p) (p₂ := p')
        (l₁ := m) (l₂ := C.φ p)
        hp_mem_m hp'_mem_m hp_mem_phi_p hp'_mem_phi_p)
    rcases h with hpp' | hlin
    · exact (hp'nep hpp'.symm).elim
    · exact hlin

  -- Contradiction with `m ≠ ℓ`.
  exact hm_ne (by simpa [hℓ] using hm_eq_phi_p)

/-- If the order is odd, `p` is an absolute point, `ℓ = C.φ p` is its absolute line,
and `m ≠ ℓ` is another line through `p`, then `m` contains another absolute point
distinct from `p`. -/
lemma exists_other_absPoint_on_line_through_absPoint_of_order_odd
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Fintype L]
    (C : Polarity P L)
    (hq_odd : Configuration.ProjectivePlane.order P L % 2 = 1)
    {p : P} (hp : p ∈ polarity_absolutePoints C)
    {ℓ m : L} (hℓ : ℓ = C.φ p) (hp_mem_m : p ∈ m) (hm_ne : m ≠ ℓ) :
    ∃ p' : P, p' ≠ p ∧ p' ∈ m ∧ p' ∈ polarity_absolutePoints C := by
  classical
  -- First, `m` is not absolute (your previous lemma).
  have h_nonabs_m : m ∉ polarity_absoluteLines C :=
    nonAbs_of_absPoint_other_line C hp hℓ hp_mem_m hm_ne

  -- Let S be the set of absolute points on m.
  set S : Set P := absOnLine C m

  -- p is an absolute point on m, so p ∈ S.
  have hpS : p ∈ S := by
    -- S = {x | x ∈ m ∧ x ∈ absolutePoints}
    simpa [S, absOnLine] using And.intro hp_mem_m hp

  -- We prove by contradiction: assume there is no other absolute point on m.
  by_contra h
  -- h : ¬ ∃ p', p' ≠ p ∧ p' ∈ m ∧ p' ∈ absolutePoints

  -- Then every element of S must be p, hence S ⊆ {p}.
  have hsubset : S ⊆ ({p} : Set P) := by
    intro x hxS
    have hx_line : x ∈ m := hxS.left
    have hx_abs  : x ∈ polarity_absolutePoints C := hxS.right
    have hx_eq_p : x = p := by
      by_contra hx_ne
      exact h ⟨x, hx_ne, hx_line, hx_abs⟩
    simp [Set.mem_singleton_iff, hx_eq_p]

  -- And since p ∈ S, we have {p} ⊆ S, hence S = {p}.
  have hsup : ({p} : Set P) ⊆ S := by
    intro x hx
    -- x = p, so x ∈ S because hpS : p ∈ S.
    simpa [Set.mem_singleton_iff] using hx ▸ hpS
  have hS : S = ({p} : Set P) := by
    exact Set.Subset.antisymm hsubset hsup

  -- Hence the number of absolute points on m is exactly 1.
  have h_ncard_one : (absOnLine C m).ncard = 1 := by
    simp [S, hS]

  -- By the odd-order characterization, that means m is absolute — contradiction.
  have : m ∈ polarity_absoluteLines C := by
    have := (absLine_iff_one_absPoint_of_order_odd C hq_odd m).mpr h_ncard_one
    exact this
  exact h_nonabs_m this

/-- In a projective plane, if `m₁ ≠ m₂` are two distinct lines through a point `p`,
and `p₁ ≠ p` lies on `m₁` while `p₂ ≠ p` lies on `m₂`, then `p₁ ≠ p₂`. -/
lemma ne_of_points_on_distinct_lines_through
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    {p p₁ p₂ : P} {m₁ m₂ : L}
    (hp_m₁ : p ∈ m₁) (hp₁_m₁ : p₁ ∈ m₁) (hp₁_ne_p : p₁ ≠ p)
    (hp_m₂ : p ∈ m₂) (hp₂_m₂ : p₂ ∈ m₂) --(hp₂_ne_p : p₂ ≠ p)
    (hm₁_ne_m₂ : m₁ ≠ m₂) :
    p₁ ≠ p₂ := by
  classical
  by_contra h
  -- From `p₂ ∈ m₂` and `p₁ = p₂`, we also have `p₁ ∈ m₂`.
  have hp₁_m₂ : p₁ ∈ m₂ := by simpa [h] using hp₂_m₂
  -- Apply the "two points on two lines" lemma:
  -- either the points are equal or the lines are equal.
  have h' :=
    (Configuration.Nondegenerate.eq_or_eq
      (P := P) (L := L)
      (p₁ := p) (p₂ := p₁)
      (l₁ := m₁) (l₂ := m₂)
      hp_m₁ hp₁_m₁ hp_m₂ hp₁_m₂)
  rcases h' with hpp | hll
  · exact hp₁_ne_p hpp.symm
  · exact hm₁_ne_m₂ hll

/-- If the order is odd and `p` is an absolute point, then there exists an injective map
from the set of lines through `p` to the set of absolute points **such that the image point
lies on the originating line**. -/
lemma exists_injective_map_linesThrough_to_absPoints_of_order_odd
    {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] [Fintype P] [Fintype L]
    (C : Polarity P L)
    (hq_odd : Configuration.ProjectivePlane.order P L % 2 = 1)
    {p : P} (hp : p ∈ polarity_absolutePoints C) :
  ∃ f :
      ({m : L // p ∈ m}) → {x : P // x ∈ polarity_absolutePoints C},
      Function.Injective f
      ∧ ∀ (m : {m : L // p ∈ m}), (f m : P) ∈ (m : L) := by
  classical
  -- absolute line of `p`
  let ℓ : L := C.φ p
  have hp_mem_ℓ : p ∈ ℓ := by simpa [polarity_absolutePoints] using hp

  -- Choose a *different* absolute point on a non-absolute line through `p`.
  -- This exists by your earlier lemma (use whatever name you have for it).
  have chooseOther :
      ∀ (m : {m : L // p ∈ m}), m.val ≠ ℓ →
        ∃ x : P, x ≠ p ∧ x ∈ m.val ∧ x ∈ polarity_absolutePoints C :=
    by
      intro m hne
      -- apply the lemma that guarantees another absolute point on `m` (since `m ≠ ℓ`)
      obtain ⟨x, hx_ne, hx_mem, hx_abs⟩ :=
        exists_other_absPoint_on_line_through_absPoint_of_order_odd
          C hq_odd hp (rfl : ℓ = C.φ p) (m.property) hne
      exact ⟨x, hx_ne, hx_mem, hx_abs⟩

  -- Define the map:
  --  * If m = ℓ, send m ↦ p.
  --  * If m ≠ ℓ, send m ↦ some other absolute point on m (guaranteed to be ≠ p).
  let f : ({m : L // p ∈ m}) → {x : P // x ∈ polarity_absolutePoints C} :=
    fun m =>
      if h : m.val = ℓ then
        ⟨p, hp⟩
      else
        let hExist := chooseOther m h
        let x := Classical.choose hExist
        let hx := Classical.choose_spec hExist
        -- hx : x ≠ p ∧ x ∈ m.val ∧ x ∈ polarity_absolutePoints C
        ⟨x, hx.right.right⟩

  refine ⟨f, ?inj, ?onLine⟩

  -- Injectivity: if f m₁ = f m₂, then m₁ = m₂.
  · intro m₁ m₂ hEq
    by_cases h1 : m₁.val = ℓ
    · -- m₁ maps to p
      by_cases h2 : m₂.val = ℓ
      · -- both map to p → lines equal
        have : m₁.val = m₂.val := by simp [h1, h2]
        exact Subtype.ext (by simp [this])
      · -- m₂ ≠ ℓ, so f m₂ is "other" ≠ p, contradiction
        let hExist := chooseOther m₂ h2
        let x2 := Classical.choose hExist
        have hx2 :
            x2 ≠ p ∧ x2 ∈ m₂.val ∧ x2 ∈ polarity_absolutePoints C :=
          Classical.choose_spec hExist
        have hx2_abs : x2 ∈ polarity_absolutePoints C := hx2.right.right
        dsimp [f] at hEq
        have : p = x2 := by
          simpa [dif_neg h2, dif_pos h1, hx2_abs]
            using congrArg Subtype.val hEq
        exact (hx2.left this.symm).elim
    · -- m₁ ≠ ℓ
      by_cases h2 : m₂.val = ℓ
      · -- symmetric to the previous case
        let hExist1 := chooseOther m₁ h1
        let x1 := Classical.choose hExist1
        have hx1 :
            x1 ≠ p ∧ x1 ∈ m₁.val ∧ x1 ∈ polarity_absolutePoints C :=
          Classical.choose_spec hExist1
        have hx1_abs : x1 ∈ polarity_absolutePoints C := hx1.right.right
        dsimp [f] at hEq
        have : x1 = p := by
          simpa [dif_neg h1, dif_pos h2, hx1_abs]
            using congrArg Subtype.val hEq
        exact (hx1.left this).elim
      · -- both m₁, m₂ are ≠ ℓ: both map to "other" absolute points x₁, x₂
        let hExist1 := chooseOther m₁ h1
        let x1 := Classical.choose hExist1
        have hx1 :
            x1 ≠ p ∧ x1 ∈ m₁.val ∧ x1 ∈ polarity_absolutePoints C :=
          Classical.choose_spec hExist1
        have hx1_mem : x1 ∈ m₁.val := hx1.right.left
        have hx1_abs : x1 ∈ polarity_absolutePoints C := hx1.right.right

        let hExist2 := chooseOther m₂ h2
        let x2 := Classical.choose hExist2
        have hx2 :
            x2 ≠ p ∧ x2 ∈ m₂.val ∧ x2 ∈ polarity_absolutePoints C :=
          Classical.choose_spec hExist2
        have hx2_mem : x2 ∈ m₂.val := hx2.right.left
        have hx2_abs : x2 ∈ polarity_absolutePoints C := hx2.right.right

        dsimp [f] at hEq
        -- Equality of subtypes ⇒ equality of underlying values.
        have hx : x1 = x2 := by
          simpa [dif_neg h1, dif_neg h2] using congrArg Subtype.val hEq

        -- Now use uniqueness of the line through two distinct points `p` and `x1`.
        have hm_eq : m₁.val = m₂.val := by
          have h :=
            (Configuration.Nondegenerate.eq_or_eq
              (P := P) (L := L)
              (p₁ := p) (p₂ := x1)
              (l₁ := m₁.val) (l₂ := m₂.val)
              (m₁.property)            -- p ∈ m₁
              (by simpa using hx1_mem)  -- x1 ∈ m₁
              (m₂.property)             -- p ∈ m₂
              (by simpa [hx] using hx2_mem)) -- x1 ∈ m₂ via x2 and hx
          rcases h with hx1_eq_p | hlines
          · exact (hx1.left hx1_eq_p.symm).elim
          · exact hlines
        exact Subtype.ext (by simpa using hm_eq)

  -- For every m, the chosen point lies on m.
  · intro m
    by_cases h : m.val = ℓ
    · -- `f m = ⟨p, _⟩`, and `p ∈ ℓ = m.val`
      -- turn `p ∈ ℓ` into `p ∈ m.val` via `h`
      have : p ∈ m.val := by simpa [h] using hp_mem_ℓ
      -- now unfold `f` and coe; the point is `p`
      simpa [f, h] using this
    · -- `f m = ⟨x, _⟩` for some `x ∈ m.val`
      let hExist := chooseOther m h
      let x := Classical.choose hExist
      have hx :
          x ≠ p ∧ x ∈ m.val ∧ x ∈ polarity_absolutePoints C :=
        Classical.choose_spec hExist
      have hx_mem : x ∈ m.val := hx.right.left
      simpa [f, dif_neg h] using hx_mem

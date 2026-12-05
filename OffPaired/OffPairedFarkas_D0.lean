import HodgeComputer.Verify
import HodgeComputer.Sextic

/-!
# Fixed-denominator Farkas obstructions for `off-paired` (HandMan-α, 2026-12-05)

A finitely supported integer functional `L y` on the coefficients of a six-variable
polynomial, and a kernel-decidable checker showing that `L y` kills every product `P * g`
for a sparse integer polynomial `g`. Exponents are 6-tuples of naturals and coefficients
are integers, so `decide +kernel` only uses GMP-accelerated `Nat`/`Int` arithmetic.
Exploratory; NOT part of the protected repository contract.
-/

set_option autoImplicit false
open MvPolynomial HodgeComputer HodgeComputer.Sextic

namespace OffPairedFarkas

abbrev T6 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def toFun (t : T6) : Fin 6 → ℕ := ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2]
def ofFun (f : Fin 6 → ℕ) : T6 := (f 0, f 1, f 2, f 3, f 4, f 5)

lemma toFun_ofFun (f : Fin 6 → ℕ) : toFun (ofFun f) = f := by
  funext i; fin_cases i <;> rfl
lemma ofFun_toFun (t : T6) : ofFun (toFun t) = t := rfl

def add6 (a b : T6) : T6 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1,
    a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2 + b.2.2.2.2.2)
def sub6 (a b : T6) : T6 :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2.1 - b.2.2.2.1,
    a.2.2.2.2.1 - b.2.2.2.2.1, a.2.2.2.2.2 - b.2.2.2.2.2)

lemma toFun_add6 (a b : T6) : toFun (add6 a b) = toFun a + toFun b := by
  funext i; fin_cases i <;> rfl
lemma toFun_sub6 (a b : T6) : toFun (sub6 a b) = toFun a - toFun b := by
  funext i; fin_cases i <;> rfl
def le6 (a b : T6) : Bool :=
  a.1 ≤ b.1 && a.2.1 ≤ b.2.1 && a.2.2.1 ≤ b.2.2.1 && a.2.2.2.1 ≤ b.2.2.2.1 &&
  a.2.2.2.2.1 ≤ b.2.2.2.2.1 && a.2.2.2.2.2 ≤ b.2.2.2.2.2

lemma le6_iff (a b : T6) : le6 a b = true ↔ ∀ i, toFun a i ≤ toFun b i := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := b
  simp only [le6, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩

noncomputable def toF (t : T6) : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm (toFun t)

lemma toF_apply (t : T6) (i : Fin 6) : toF t i = toFun t i := rfl

lemma toF_add (a b : T6) : toF a + toF b = toF (add6 a b) := by
  ext i; simp [toF_apply, toFun_add6]

lemma toF_inj {a b : T6} : toF a = toF b ↔ a = b := by
  constructor
  · intro h
    have : toFun a = toFun b := by funext i; rw [← toF_apply, h, toF_apply]
    rw [← ofFun_toFun a, this, ofFun_toFun]
  · rintro rfl; rfl

lemma toF_ofFun (m : Fin 6 →₀ ℕ) : toF (ofFun ⇑m) = m := by
  ext i; simp [toF_apply, toFun_ofFun]

/-- Sparse polynomial / functional with integer coefficients. -/
abbrev SP := List (T6 × ℤ)

noncomputable def denote (p : SP) : Poly := (p.map fun t => monomial (toF t.1) (t.2 : ℂ)).sum

noncomputable def L (y : SP) (p : Poly) : ℂ := (y.map fun t => (t.2 : ℂ) * p.coeff (toF t.1)).sum

lemma L_add (y : SP) (p q : Poly) : L y (p + q) = L y p + L y q := by
  induction y with
  | nil => simp [L]
  | cons t y ih =>
    simp only [L, List.map_cons, List.sum_cons] at *
    rw [ih]; simp; ring

lemma L_C_mul (y : SP) (a : ℂ) (p : Poly) : L y (C a * p) = a * L y p := by
  induction y with
  | nil => simp [L]
  | cons t y ih =>
    simp only [L, List.map_cons, List.sum_cons] at *
    rw [ih, coeff_C_mul]; ring

lemma L_neg (y : SP) (p : Poly) : L y (-p) = - L y p := by
  have h := L_C_mul y (-1) p
  simpa using h

lemma L_sub (y : SP) (p q : Poly) : L y (p - q) = L y p - L y q := by
  rw [sub_eq_add_neg, L_add, L_neg, sub_eq_add_neg]

noncomputable def Lhom (y : SP) : Poly →+ ℂ :=
  { toFun := L y
    map_zero' := by simpa using L_C_mul y 0 0
    map_add' := L_add y }

/-- If `L y` kills `monomial m 1 * g` for every `m`, it kills every multiple of `g`. -/
lemma kill (y : SP) (g : Poly) (h : ∀ m : Fin 6 →₀ ℕ, L y (monomial m 1 * g) = 0)
    (P : Poly) : L y (P * g) = 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have : monomial u a * g = C a * (monomial u 1 * g) := by
      rw [← mul_assoc, C_mul_monomial, mul_one]
    rw [this, L_C_mul, h, mul_zero]
  | add p q hp hq => rw [add_mul, L_add, hp, hq, add_zero]

/-! ## Computable side -/

def inner (g : SP) (m s : T6) : ℤ := (g.map fun e => if add6 m e.1 = s then e.2 else 0).sum

def cval (y g : SP) (m : T6) : ℤ := (y.map fun s => s.2 * inner g m s.1).sum

def cands (y g : SP) : List T6 :=
  y.flatMap fun s => (g.filter fun e => le6 e.1 s.1).map fun e => sub6 s.1 e.1

def check (y g : SP) : Bool := (cands y g).all fun m => cval y g m == 0

/-! ## Bridge -/

lemma denote_cons (e : T6 × ℤ) (g : SP) :
    denote (e :: g) = monomial (toF e.1) (e.2 : ℂ) + denote g := by
  simp [denote]

lemma coeff_monomial_mul_denote (g : SP) (m n : Fin 6 →₀ ℕ) :
    (monomial m 1 * denote g).coeff n =
      (g.map fun e => if m + toF e.1 = n then (e.2 : ℂ) else 0).sum := by
  induction g with
  | nil => simp [denote]
  | cons e g ih =>
    rw [denote_cons, mul_add, List.map_cons, List.sum_cons, ← ih, monomial_mul_monomial, one_mul]
    simp

lemma inner_cast (g : SP) (m : Fin 6 →₀ ℕ) (s : T6) :
    (g.map fun e => if m + toF e.1 = toF s then (e.2 : ℂ) else 0).sum =
      ((inner g (ofFun ⇑m) s : ℤ) : ℂ) := by
  induction g with
  | nil => simp [inner]
  | cons e g ih =>
    simp only [inner, List.map_cons, List.sum_cons, Int.cast_add] at *
    rw [ih]
    have hiff : (m + toF e.1 = toF s) ↔ (add6 (ofFun ⇑m) e.1 = s) := by
      conv_lhs => rw [← toF_ofFun m]
      rw [toF_add, toF_inj]
    by_cases h : add6 (ofFun ⇑m) e.1 = s
    · simp [hiff, h]
    · simp [hiff, h]

lemma L_monomial_mul_denote (y g : SP) (m : Fin 6 →₀ ℕ) :
    L y (monomial m 1 * denote g) = ((cval y g (ofFun ⇑m) : ℤ) : ℂ) := by
  induction y with
  | nil => simp [L, cval]
  | cons s y ih =>
    simp only [L, cval, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul] at *
    rw [ih, coeff_monomial_mul_denote, inner_cast]

lemma list_exists_ne_zero {α : Type*} (l : List α) (f : α → ℤ) (h : (l.map f).sum ≠ 0) :
    ∃ a ∈ l, f a ≠ 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : f a = 0
    · obtain ⟨b, hb, hfb⟩ := ih (by simpa [ha] using h)
      exact ⟨b, List.mem_cons_of_mem _ hb, hfb⟩
    · exact ⟨a, List.mem_cons_self, ha⟩

lemma mem_cands_of_ne (y g : SP) (m : T6) (hne : cval y g m ≠ 0) : m ∈ cands y g := by
  obtain ⟨s, hs, hs0⟩ := list_exists_ne_zero y (fun s => s.2 * inner g m s.1) hne
  have hin : inner g m s.1 ≠ 0 := right_ne_zero_of_mul hs0
  obtain ⟨e, he, he0⟩ := list_exists_ne_zero g (fun e => if add6 m e.1 = s.1 then e.2 else 0) hin
  have hme : add6 m e.1 = s.1 := by
    by_contra hh; exact he0 (by simp [hh])
  have hfun : toFun m + toFun e.1 = toFun s.1 := by
    rw [← hme, toFun_add6]
  have hle : le6 e.1 s.1 = true := by
    rw [le6_iff]; intro i; rw [← hfun]; simp
  have hsub : sub6 s.1 e.1 = m := by
    rw [← ofFun_toFun (sub6 s.1 e.1), toFun_sub6, ← hfun]
    have : toFun m + toFun e.1 - toFun e.1 = toFun m := by funext i; simp
    rw [this, ofFun_toFun]
  simp only [cands, List.mem_flatMap, List.mem_map, List.mem_filter]
  exact ⟨s, hs, e, ⟨he, hle⟩, hsub⟩

lemma check_sound (y g : SP) (hc : check y g = true) (m : T6) : cval y g m = 0 := by
  by_contra hne
  have hmem := mem_cands_of_ne y g m hne
  simp only [check, List.all_eq_true, beq_iff_eq] at hc
  exact hne (hc m hmem)

lemma kill_denote (y g : SP) (hc : check y g = true) (P : Poly) : L y (P * denote g) = 0 :=
  kill y _ (fun m => by rw [L_monomial_mul_denote, check_sound y g hc]; simp) P

lemma L_denote (y p : SP) : L y (denote p) = ((cval y p (0,0,0,0,0,0) : ℤ) : ℂ) := by
  have h := L_monomial_mul_denote y p 0
  simpa using h.trans (by rfl)

/-! ## Derivatives and evaluation of sparse polynomials -/

def dec6 (i : Fin 6) (t : T6) : T6 := ofFun (Function.update (toFun t) i (toFun t i - 1))

def dSP (i : Fin 6) (g : SP) : SP :=
  g.map fun t => (dec6 i t.1, t.2 * (toFun t.1 i : ℤ))

lemma toF_sub_single (s : T6) (i : Fin 6) :
    toF s - Finsupp.single i 1 = toF (dec6 i s) := by
  ext j
  simp only [Finsupp.coe_tsub, Pi.sub_apply, toF_apply, dec6, toFun_ofFun]
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update, h]

lemma pderiv_denote (i : Fin 6) (g : SP) : pderiv i (denote g) = denote (dSP i g) := by
  induction g with
  | nil => simp [denote, dSP]
  | cons t g ih =>
    rw [denote_cons, map_add, ih]
    simp only [dSP, List.map_cons] at *
    rw [denote_cons, pderiv_monomial, toF_sub_single]
    congr 2
    push_cast [toF_apply]; rfl

lemma eval_monomial_toF (x : Fin 6 → ℂ) (e : T6) (c : ℂ) :
    eval x (monomial (toF e) c) =
      c * (x 0 ^ e.1 * x 1 ^ e.2.1 * x 2 ^ e.2.2.1 * x 3 ^ e.2.2.2.1 *
        x 4 ^ e.2.2.2.2.1 * x 5 ^ e.2.2.2.2.2) := by
  rw [eval_monomial, Finsupp.prod_fintype]
  · simp [Fin.prod_univ_six, toF_apply, toFun]
  · intro i; simp

/-! ## The E1-only obstruction -/

/-- If `L y` kills all multiples of every `∂ᵢF` and of `F`, and `L y (A*D) ≠ 0`,
then no certificate with the fixed denominator `D` exists (any numerators, any quotient,
any numerator degree; `IsRelPrime F D` is taken from `Verify`). -/
theorem no_certificate_E1 (F A D : Poly) (d : ℕ) (y : SP)
    (hF : ∀ P i, L y (P * pderiv i F) = 0) (hFF : ∀ P, L y (P * F) = 0)
    (hAD : L y (A * D) ≠ 0) :
    ¬ ∃ N Q, Verify F A d 1 D N Q := by
  rintro ⟨N, Q, h⟩
  have hid := h.identity
  simp only [defect, Nat.cast_one, one_mul] at hid
  have hdvd : F ∣ D * (A * D - HodgeTestbed.directional F N) :=
    ⟨F * Q - HodgeTestbed.divergenceNumerator D N, by linear_combination hid⟩
  obtain ⟨R, hR⟩ := h.denominator_legal.dvd_of_dvd_mul_left hdvd
  have hL := congrArg (L y) hR
  rw [L_sub] at hL
  have hdir : L y (HodgeTestbed.directional F N) = 0 := by
    unfold HodgeTestbed.directional
    change Lhom y (∑ i, pderiv i F * N i) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    change L y (pderiv i F * N i) = 0
    rw [mul_comm]; exact hF _ i
  rw [hdir, sub_zero, mul_comm F R, hFF] at hL
  exact hAD hL

def checkE1 (y gFF pAD : SP) : Bool :=
  (List.finRange 6).all (fun i => check y (dSP i gFF)) && check y gFF &&
    cval y pAD (0,0,0,0,0,0) != 0

/-- Wrapper: `gFF = sF·F` and `pAD = sA·(A*D)` as sparse integer polynomials. -/
theorem no_certificate_of_checkE1 (F A D : Poly) (d : ℕ) (y gFF pAD : SP) (sF sA : ℂ)
    (hsF : sF ≠ 0) (hFF : C sF * F = denote gFF) (hAD : C sA * (A * D) = denote pAD)
    (hc : checkE1 y gFF pAD = true) :
    ¬ ∃ N Q, Verify F A d 1 D N Q := by
  simp only [checkE1, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨hi, hF⟩, hv⟩ := hc
  refine no_certificate_E1 F A D d y ?_ ?_ ?_
  · intro P i
    have h1 : P * pderiv i F = (C sF⁻¹ * P) * pderiv i (C sF * F) := by
      rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
      rw [show C sF⁻¹ * P * (C sF * (pderiv i) F) = C (sF⁻¹ * sF) * (P * (pderiv i) F) by
        rw [C_mul]; ring, inv_mul_cancel₀ hsF, C_1, one_mul]
    rw [h1, hFF, pderiv_denote]; exact kill_denote y _ (hi i) _
  · intro P
    have h1 : P * F = (C sF⁻¹ * P) * (C sF * F) := by
      rw [show C sF⁻¹ * P * (C sF * F) = C (sF⁻¹ * sF) * (P * F) by rw [C_mul]; ring,
        inv_mul_cancel₀ hsF, C_1, one_mul]
    rw [h1, hFF]; exact kill_denote y _ hF _
  · intro h0
    have := L_C_mul y sA (A * D)
    rw [h0, mul_zero, hAD, L_denote] at this
    exact hv (by exact_mod_cast this)

/-- Same as `no_certificate_of_checkE1`, with the eight checks supplied separately
(so each `decide +kernel` runs in its own declaration). -/
theorem no_certificate_of_checks (F A D : Poly) (d : ℕ) (y gFF pAD : SP) (sF sA : ℂ)
    (hsF : sF ≠ 0) (hFF : C sF * F = denote gFF) (hAD : C sA * (A * D) = denote pAD)
    (h0 : check y (dSP 0 gFF) = true) (h1 : check y (dSP 1 gFF) = true)
    (h2 : check y (dSP 2 gFF) = true) (h3 : check y (dSP 3 gFF) = true)
    (h4 : check y (dSP 4 gFF) = true) (h5 : check y (dSP 5 gFF) = true)
    (hF : check y gFF = true) (hv : (cval y pAD (0,0,0,0,0,0) != 0) = true) :
    ¬ ∃ N Q, Verify F A d 1 D N Q := by
  refine no_certificate_of_checkE1 F A D d y gFF pAD sF sA hsF hFF hAD ?_
  have hi : ∀ i : Fin 6, check y (dSP i gFF) = true := by
    intro i; fin_cases i
    exacts [h0, h1, h2, h3, h4, h5]
  simp only [checkE1, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
  exact ⟨⟨hi, hF⟩, hv⟩

/-! ## E2 obstructions: several functionals at once, and derivatives -/

def smulSP (k : ℤ) (y : SP) : SP := y.map fun t => (t.1, k * t.2)

lemma L_smulSP (k : ℤ) (y : SP) (p : Poly) : L (smulSP k y) p = k * L y p := by
  induction y with
  | nil => simp [L, smulSP]
  | cons t y ih =>
    simp only [L, smulSP, List.map_cons, List.sum_cons] at *
    rw [ih]; push_cast; ring

def inc6 (i : Fin 6) (t : T6) : T6 := ofFun (Function.update (toFun t) i (toFun t i + 1))

def upSP (i : Fin 6) (y : SP) : SP := y.map fun t => (inc6 i t.1, t.2 * ((toFun t.1 i : ℤ) + 1))

lemma toF_add_single (s : T6) (i : Fin 6) :
    toF s + Finsupp.single i 1 = toF (inc6 i s) := by
  ext j
  simp only [Finsupp.coe_add, Pi.add_apply, toF_apply, inc6, toFun_ofFun]
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update, h]

/-- `L y ∘ ∂ᵢ = L (upSP i y)`. -/
lemma L_pderiv (i : Fin 6) (y : SP) (Q : Poly) : L y (pderiv i Q) = L (upSP i y) Q := by
  induction y with
  | nil => simp [L, upSP]
  | cons t y ih =>
    simp only [L, upSP, List.map_cons, List.sum_cons] at *
    rw [ih, coeff_pderiv, toF_add_single]
    push_cast [toF_apply]; ring

abbrev MSP := List (SP × SP)

def mval (ps : MSP) (m : T6) : ℤ := (ps.map fun p => cval p.1 p.2 m).sum
def mcands (ps : MSP) : List T6 := ps.flatMap fun p => cands p.1 p.2
def mcheck (ps : MSP) : Bool := (mcands ps).all fun m => mval ps m == 0

lemma mcheck_sound (ps : MSP) (hc : mcheck ps = true) (m : T6) : mval ps m = 0 := by
  by_contra hne
  obtain ⟨p, hp, hp0⟩ := list_exists_ne_zero ps (fun p => cval p.1 p.2 m) hne
  have hmem : m ∈ mcands ps := by
    simp only [mcands, List.mem_flatMap]
    exact ⟨p, hp, mem_cands_of_ne _ _ _ hp0⟩
  simp only [mcheck, List.all_eq_true, beq_iff_eq] at hc
  exact hne (hc m hmem)

noncomputable def Lsum (ps : MSP) (P : Poly) : ℂ := (ps.map fun p => L p.1 (P * denote p.2)).sum

lemma Lsum_monomial (ps : MSP) (m : Fin 6 →₀ ℕ) :
    Lsum ps (monomial m 1) = ((mval ps (ofFun ⇑m) : ℤ) : ℂ) := by
  induction ps with
  | nil => simp [Lsum, mval]
  | cons p ps ih =>
    simp only [Lsum, mval, List.map_cons, List.sum_cons, Int.cast_add] at *
    rw [ih, L_monomial_mul_denote]

lemma kill_multi (ps : MSP) (hc : mcheck ps = true) (P : Poly) : Lsum ps P = 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have h1 : ∀ qs : MSP, Lsum qs (monomial u a) = a * Lsum qs (monomial u 1) := by
      intro qs
      induction qs with
      | nil => simp [Lsum]
      | cons q qs ih =>
        simp only [Lsum, List.map_cons, List.sum_cons] at *
        rw [ih, show monomial u a * denote q.2 = C a * (monomial u 1 * denote q.2) by
          rw [← mul_assoc, C_mul_monomial, mul_one], L_C_mul]
        ring
    rw [h1, Lsum_monomial, mcheck_sound ps hc]; simp
  | add p q hp hq =>
    have h2 : ∀ qs : MSP, Lsum qs (p + q) = Lsum qs p + Lsum qs q := by
      intro qs
      induction qs with
      | nil => simp [Lsum]
      | cons r qs ih =>
        simp only [Lsum, List.map_cons, List.sum_cons] at *
        rw [ih, add_mul, L_add]; ring
    rw [h2, hp, hq, add_zero]

/-- Scaling helper: if `C s * X = denote g` with `s ≠ 0`, then `L y (P*X) = s⁻¹ * L y (P * denote g)`. -/
lemma L_mul_scaled (y : SP) (P X : Poly) (s : ℂ) (g : SP) (hs : s ≠ 0)
    (hg : C s * X = denote g) : L y (P * X) = s⁻¹ * L y (P * denote g) := by
  rw [← hg, show P * (C s * X) = C s * (P * X) by ring, L_C_mul, ← mul_assoc,
    inv_mul_cancel₀ hs, one_mul]

/-- E2-type obstruction (the cleared identity is used modulo `F` after removing one `F`).
`y` acts on the first equation, `ℓ` on the second; `ℓ` must kill multiples of `F`. -/
theorem no_certificate_E2 (F A D : Poly) (d : ℕ) (y ℓ : SP)
    (hc : ∀ P i, L y (P * pderiv i F) + L (upSP i ℓ) (P * D) - 2 * L ℓ (P * pderiv i D) = 0)
    (ha : ∀ P, L y (P * F) + L ℓ (P * D) = 0)
    (hb : ∀ P, L ℓ (P * F) = 0)
    (hAD : L y (A * D) ≠ 0) :
    ¬ ∃ N Q, Verify F A d 1 D N Q := by
  rintro ⟨N, Q, h⟩
  have hid := h.identity
  simp only [defect, Nat.cast_one, one_mul] at hid
  have hdvd : F ∣ D * (A * D - HodgeTestbed.directional F N) :=
    ⟨F * Q - HodgeTestbed.divergenceNumerator D N, by linear_combination hid⟩
  obtain ⟨R, hR⟩ := h.denominator_legal.dvd_of_dvd_mul_left hdvd
  have hII : D * R + HodgeTestbed.divergenceNumerator D N = F * Q := by
    have h0 : F * (D * R + HodgeTestbed.divergenceNumerator D N - F * Q) = 0 := by
      linear_combination hid - D * hR
    have := (mul_eq_zero.mp h0).resolve_left h.hypersurface_ne_zero
    linear_combination this
  -- per-coordinate identity
  have hi : ∀ i, L y (pderiv i F * N i) =
      - L ℓ (D * pderiv i (N i) - pderiv i D * N i) := by
    intro i
    have h1 := hc (N i) i
    rw [← L_pderiv, pderiv_mul] at h1
    rw [mul_comm (pderiv i F), L_sub]
    rw [L_add] at h1
    rw [show pderiv i (N i) * D = D * pderiv i (N i) by ring,
      show N i * pderiv i D = pderiv i D * N i by ring] at h1
    linear_combination h1
  have hdir : L y (HodgeTestbed.directional F N) =
      - L ℓ (HodgeTestbed.divergenceNumerator D N) := by
    unfold HodgeTestbed.directional HodgeTestbed.divergenceNumerator
      HodgeTestbed.divergence HodgeTestbed.directional
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    change Lhom y (∑ i, pderiv i F * N i) = - Lhom ℓ (∑ i, (D * pderiv i (N i) - pderiv i D * N i))
    rw [map_sum, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => hi i)
  have hL := congrArg (L y) hR
  rw [L_sub, hdir, mul_comm F R, ← sub_eq_zero] at hL
  have hRD := ha R
  have hQ := hb Q
  have hIIL := congrArg (L ℓ) hII
  rw [L_add, mul_comm F Q, hQ, mul_comm D R] at hIIL
  apply hAD
  linear_combination hL + hRD - hIIL

end OffPairedFarkas

open MvPolynomial HodgeComputer HodgeComputer.Sextic

namespace OffPaired
open OffPairedFarkas

/-- The `off-paired` target, transcribed from `data/off-paired/instance.rec`
(variables X0 X1 X2 Y0 Y1 Y2 ↦ X 0 … X 5). -/
noncomputable def F : Poly :=
    C (1 : ℂ) * X 0 ^ 6 +
    C (1/2 : ℂ) * X 0 ^ 3 * X 1 * X 3 * X 4 +
    C (1/3 : ℂ) * X 0 ^ 2 * X 1 * X 2 * X 3 * X 5 +
    C (1 : ℂ) * X 1 ^ 6 +
    C (1/2 : ℂ) * X 1 ^ 3 * X 2 * X 4 * X 5 +
    C (1 : ℂ) * X 2 ^ 6 +
    C (1 : ℂ) * X 3 ^ 6 +
    C (1 : ℂ) * X 4 ^ 6 +
    C (1 : ℂ) * X 5 ^ 6

noncomputable def A : Poly := C (1 : ℂ) * X 0 ^ 3 * X 3 ^ 3

end OffPaired

open OffPairedFarkas in
def gFF : OffPairedFarkas.SP := [((6,0,0,0,0,0), (6 : ℤ)),
    ((3,1,0,1,1,0), (3 : ℤ)),
    ((2,1,1,1,0,1), (2 : ℤ)),
    ((0,6,0,0,0,0), (6 : ℤ)),
    ((0,3,1,0,1,1), (3 : ℤ)),
    ((0,0,6,0,0,0), (6 : ℤ)),
    ((0,0,0,6,0,0), (6 : ℤ)),
    ((0,0,0,0,6,0), (6 : ℤ)),
    ((0,0,0,0,0,6), (6 : ℤ))]

open OffPairedFarkas in
lemma hFF : MvPolynomial.C (6 : ℂ) * OffPaired.F = OffPairedFarkas.denote gFF := by
  apply MvPolynomial.funext; intro x
  simp [OffPaired.F, gFF, denote, eval_monomial_toF]; ring

namespace Inst_D0
open OffPairedFarkas

noncomputable def D : Poly :=
    C (1 : ℂ) * X 0 ^ 4 +
    C (1/4 : ℂ) * X 0 * X 1 * X 3 * X 4 +
    C (1/9 : ℂ) * X 1 * X 2 * X 3 * X 5

/-- E1 part of the Farkas vector from `y_D0.json` (5 entries), times 3. -/
def y : SP := [((7,0,0,3,0,0), (3 : ℤ)),
    ((2,3,0,3,2,0), (8 : ℤ)),
    ((1,6,0,3,0,0), (3 : ℤ)),
    ((1,3,1,3,1,1), (-18 : ℤ)),
    ((1,0,0,9,0,0), (-6 : ℤ))]

/-- E2 part: `λ ∘ NF_F` expanded on raw degree-8 monomials (1 entries), times 3.
(`λ` in `y_D0.json` has 1 entries on normal-form rows.) -/
def ℓ : SP := [((5,0,0,3,0,0), (9 : ℤ))]

def gD : SP := [((4,0,0,0,0,0), (36 : ℤ)),
    ((1,1,0,1,1,0), (9 : ℤ)),
    ((0,1,1,1,0,1), (4 : ℤ))]

def pAD : SP := [((7,0,0,3,0,0), (36 : ℤ)),
    ((4,1,0,4,1,0), (9 : ℤ)),
    ((3,1,1,4,0,1), (4 : ℤ))]

lemma hD : C (36 : ℂ) * D = denote gD := by
  apply MvPolynomial.funext; intro x
  simp [D, gD, denote, eval_monomial_toF]; ring

lemma hAD : C (36 : ℂ) * (OffPaired.A * D) = denote pAD := by
  apply MvPolynomial.funext; intro x
  simp [OffPaired.A, D, pAD, denote, eval_monomial_toF]; ring

def msC (i : Fin 6) : MSP :=
  [(smulSP 36 y, dSP i gFF), (smulSP 6 (upSP i ℓ), gD), (smulSP (-12) ℓ, dSP i gD)]
def msA : MSP := [(smulSP 36 y, gFF), (smulSP 6 ℓ, gD)]

lemma hm0 : mcheck (msC 0) = true := by decide +kernel
lemma hm1 : mcheck (msC 1) = true := by decide +kernel
lemma hm2 : mcheck (msC 2) = true := by decide +kernel
lemma hm3 : mcheck (msC 3) = true := by decide +kernel
lemma hm4 : mcheck (msC 4) = true := by decide +kernel
lemma hm5 : mcheck (msC 5) = true := by decide +kernel
lemma hmA : mcheck msA = true := by decide +kernel
lemma hmB : check ℓ gFF = true := by decide +kernel
lemma hv : (cval y pAD (0,0,0,0,0,0) != 0) = true := by decide +kernel

lemma hmC (i : Fin 6) : mcheck (msC i) = true := by
  fin_cases i
  exacts [hm0, hm1, hm2, hm3, hm4, hm5]

lemma hdF (i : Fin 6) : C (6 : ℂ) * pderiv i OffPaired.F = denote (dSP i gFF) := by
  rw [← pderiv_denote, ← hFF, pderiv_C_mul]

lemma hdD (i : Fin 6) : C (36 : ℂ) * pderiv i D = denote (dSP i gD) := by
  rw [← pderiv_denote, ← hD, pderiv_C_mul]

lemma hc (P : Poly) (i : Fin 6) :
    L y (P * pderiv i OffPaired.F) + L (upSP i ℓ) (P * D) - 2 * L ℓ (P * pderiv i D) = 0 := by
  rw [L_mul_scaled y P _ 6 _ (by norm_num) (hdF i),
    L_mul_scaled (upSP i ℓ) P D 36 gD (by norm_num) hD,
    L_mul_scaled ℓ P _ 36 _ (by norm_num) (hdD i)]
  have hm := kill_multi (msC i) (hmC i) P
  simp only [Lsum, msC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, L_smulSP] at hm
  push_cast at hm
  linear_combination (1 / (216 : ℂ)) * hm

lemma ha (P : Poly) : L y (P * OffPaired.F) + L ℓ (P * D) = 0 := by
  rw [L_mul_scaled y P _ 6 _ (by norm_num) hFF, L_mul_scaled ℓ P D 36 gD (by norm_num) hD]
  have hm := kill_multi msA hmA P
  simp only [Lsum, msA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, L_smulSP] at hm
  push_cast at hm
  linear_combination (1 / (216 : ℂ)) * hm

lemma hb (P : Poly) : L ℓ (P * OffPaired.F) = 0 := by
  rw [L_mul_scaled ℓ P _ 6 _ (by norm_num) hFF, kill_denote ℓ gFF hmB, mul_zero]

lemma hADne : L y (OffPaired.A * D) ≠ 0 := by
  intro h0
  have := L_C_mul y 36 (OffPaired.A * D)
  rw [h0, mul_zero, hAD, L_denote] at this
  have hv' := hv
  simp only [bne_iff_ne, ne_eq] at hv'
  exact hv' (by exact_mod_cast this)

/-- No certificate for `off-paired` with the fixed denominator `D = D0`
(any numerators, any quotient). The obstruction uses both equations (E1 and E2). -/
theorem no_certificate (d : ℕ) : ¬ ∃ N Q, Verify OffPaired.F OffPaired.A d 1 D N Q :=
  no_certificate_E2 OffPaired.F OffPaired.A D d y ℓ hc ha hb hADne

end Inst_D0

#print axioms Inst_D0.no_certificate

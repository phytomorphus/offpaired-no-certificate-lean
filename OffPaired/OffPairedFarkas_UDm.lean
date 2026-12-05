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

lemma check_sound (y g : SP) (hc : check y g = true) (m : T6) : cval y g m = 0 := by
  by_contra hne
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
  have hmem : m ∈ cands y g := by
    simp only [cands, List.mem_flatMap, List.mem_map, List.mem_filter]
    exact ⟨s, hs, e, ⟨he, hle⟩, hsub⟩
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

namespace Inst_UDm
open OffPairedFarkas

noncomputable def D : Poly :=
    C (1 : ℂ) * X 0 ^ 6 * X 2 * X 5 +
    C (1/2 : ℂ) * X 0 ^ 3 * X 1 * X 2 * X 3 * X 4 * X 5 +
    C (1/3 : ℂ) * X 0 ^ 2 * X 1 * X 2 ^ 2 * X 3 * X 5 ^ 2 +
    C (1 : ℂ) * X 1 ^ 6 * X 2 * X 5 +
    C (1/2 : ℂ) * X 1 ^ 3 * X 2 ^ 2 * X 4 * X 5 ^ 2 +
    C (-2 : ℂ) * X 2 ^ 4 * X 5 ^ 4 +
    C (1 : ℂ) * X 2 * X 3 ^ 6 * X 5 +
    C (1 : ℂ) * X 2 * X 4 ^ 6 * X 5

/-- Farkas functional from `y_UDm.json` (54 nonzero entries, all on E1 rows;
  scaled by the common denominator to integers). -/
def y : SP := [((11,0,0,0,3,0), (36864 : ℤ)),
    ((9,0,2,0,1,2), (9172859904 : ℤ)),
    ((8,3,0,3,0,0), (-7077888 : ℤ)),
    ((8,1,0,1,4,0), (-147456 : ℤ)),
    ((8,0,3,0,0,3), (-6879644928 : ℤ)),
    ((5,6,0,0,3,0), (12288 : ℤ)),
    ((5,4,0,4,1,0), (28311552 : ℤ)),
    ((5,2,0,2,5,0), (589824 : ℤ)),
    ((5,1,3,1,1,3), (-82555739136 : ℤ)),
    ((5,0,0,6,3,0), (12288 : ℤ)),
    ((5,0,0,0,9,0), (12288 : ℤ)),
    ((4,1,4,1,0,4), (247667217408 : ℤ)),
    ((3,9,1,0,0,1), (-1146607488 : ℤ)),
    ((3,6,2,0,1,2), (4586429952 : ℤ)),
    ((3,6,0,0,5,0), (95550624 : ℤ)),
    ((3,3,7,0,0,1), (-382202496 : ℤ)),
    ((3,3,1,0,6,1), (-382202496 : ℤ)),
    ((3,3,1,0,0,7), (-382202496 : ℤ)),
    ((3,0,8,0,1,2), (4586429952 : ℤ)),
    ((3,0,6,0,5,0), (31850208 : ℤ)),
    ((3,0,4,3,0,4), (-3343507435008 : ℤ)),
    ((3,0,2,6,1,2), (4586429952 : ℤ)),
    ((3,0,2,0,1,8), (4586429952 : ℤ)),
    ((3,0,0,0,11,0), (31850208 : ℤ)),
    ((3,0,0,0,5,6), (31850208 : ℤ)),
    ((2,9,0,3,0,0), (-2359296 : ℤ)),
    ((2,9,0,0,3,0), (35831484 : ℤ)),
    ((2,7,0,1,4,0), (-49152 : ℤ)),
    ((2,6,3,0,0,3), (-6879644928 : ℤ)),
    ((2,6,1,0,4,1), (-143325936 : ℤ)),
    ((2,5,0,5,2,0), (-1024 : ℤ)),
    ((2,3,6,0,3,0), (11943828 : ℤ)),
    ((2,3,2,0,5,2), (573303744 : ℤ)),
    ((2,3,0,9,0,0), (-2359296 : ℤ)),
    ((2,3,0,3,6,0), (-2359296 : ℤ)),
    ((2,3,0,0,9,0), (11943828 : ℤ)),
    ((2,3,0,0,3,6), (11943828 : ℤ)),
    ((2,1,0,7,4,0), (-49152 : ℤ)),
    ((2,1,0,1,10,0), (-49152 : ℤ)),
    ((2,0,9,0,0,3), (-13759289856 : ℤ)),
    ((2,0,7,0,4,1), (-47775312 : ℤ)),
    ((2,0,5,0,2,5), (-995319 : ℤ)),
    ((2,0,3,6,0,3), (-6879644928 : ℤ)),
    ((2,0,3,0,6,3), (6879644928 : ℤ)),
    ((2,0,3,0,0,9), (-13759289856 : ℤ)),
    ((2,0,1,0,10,1), (-47775312 : ℤ)),
    ((2,0,1,0,4,7), (-47775312 : ℤ)),
    ((1,8,0,5,0,0), (63700416 : ℤ)),
    ((1,5,1,5,1,1), (-254801664 : ℤ)),
    ((1,2,6,5,0,0), (21233472 : ℤ)),
    ((1,2,4,2,1,4), (743001652224 : ℤ)),
    ((1,2,0,5,6,0), (21233472 : ℤ)),
    ((1,2,0,5,0,6), (21233472 : ℤ)),
    ((1,0,4,0,5,4), (-20638934784 : ℤ))]

def pAD : SP := [((9,0,1,3,0,1), (6 : ℤ)),
    ((6,1,1,4,1,1), (3 : ℤ)),
    ((5,1,2,4,0,2), (2 : ℤ)),
    ((3,6,1,3,0,1), (6 : ℤ)),
    ((3,3,2,3,1,2), (3 : ℤ)),
    ((3,0,4,3,0,4), (-12 : ℤ)),
    ((3,0,1,9,0,1), (6 : ℤ)),
    ((3,0,1,3,6,1), (6 : ℤ))]

lemma hAD : C (6 : ℂ) * (OffPaired.A * D) = denote pAD := by
  apply MvPolynomial.funext; intro x
  simp [OffPaired.A, D, pAD, denote, eval_monomial_toF]; ring

lemma hc0 : check y (dSP 0 gFF) = true := by decide +kernel
lemma hc1 : check y (dSP 1 gFF) = true := by decide +kernel
lemma hc2 : check y (dSP 2 gFF) = true := by decide +kernel
lemma hc3 : check y (dSP 3 gFF) = true := by decide +kernel
lemma hc4 : check y (dSP 4 gFF) = true := by decide +kernel
lemma hc5 : check y (dSP 5 gFF) = true := by decide +kernel
lemma hcF : check y gFF = true := by decide +kernel
lemma hv : (cval y pAD (0,0,0,0,0,0) != 0) = true := by decide +kernel

/-- No certificate for `off-paired` with the fixed denominator `D = UDm`
(any numerators, any quotient). -/
theorem no_certificate (d : ℕ) : ¬ ∃ N Q, Verify OffPaired.F OffPaired.A d 1 D N Q :=
  no_certificate_of_checks OffPaired.F OffPaired.A D d y gFF pAD 6 6 (by norm_num) hFF hAD
    hc0 hc1 hc2 hc3 hc4 hc5 hcF hv

end Inst_UDm

#print axioms Inst_UDm.no_certificate

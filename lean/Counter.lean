import Std
/-!
A finite two-round public-coin protocol with one legal prover message (Unit)
at each round. Fresh, independent, uniform *values 0 through 7*
(three bits each). Input language {true}. All n parallel copies must accept.
The three doomed predicates are arbitrary and see all original public coins.
No cryptographic or oracle claims are formalized here.
-/
namespace RoundCheck
set_option autoImplicit false

-- Each round sends n independent three-bit values.
def Vec (α : Type) : Nat → Type
  | 0 => Unit
  | n+1 => α × Vec α n
abbrev Public := Vec (Fin 8)
abbrev Flag := Vec Bool

def eight (f : Fin 8 → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

def count : (n : Nat) → (Public n → Bool) → Nat
  | 0, f => if f () then 1 else 0
  | n+1, f => eight (fun a => count n (fun u => f (a,u)))

theorem total (n : Nat) : count n (fun _ => true) = 8^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [count,eight,ih,Nat.pow_succ]
    omega

theorem mono (n : Nat) (f g : Public n → Bool)
    (h : ∀ u, f u = true → g u = true) : count n f ≤ count n g := by
  induction n with
  | zero =>
    simp only [count]
    split
    · next e => simp [h () e]
    · exact Nat.zero_le _
  | succ n ih =>
    have k (a : Fin 8) := ih (fun u => f (a,u)) (fun u => g (a,u))
      (fun u => h (a,u))
    simp only [count,eight]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (k 0) (k 1)) (k 2)) (k 3))
      (k 4)) (k 5)) (k 6)) (k 7)

-- Whether each three-bit value is zero. Used only for the acceptance predicate
-- and counts, never imposed on the allowed doomed predicates.
def flags : (n : Nat) → Public n → Flag n
  | 0, _ => ()
  | n+1, u => (decide (u.1 = 0),flags n u.2)

def mass : (n : Nat) → (Flag n → Bool) → Nat
  | 0, f => if f () then 1 else 0
  | n+1, f => mass n (fun u => f (true,u)) + 7 * mass n (fun u => f (false,u))

theorem grouped (n : Nat) (f : Flag n → Bool) :
    count n (fun a => f (flags n a)) = mass n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let f0 : Flag n → Bool := fun u => f (true,u)
    let f1 : Flag n → Bool := fun u => f (false,u)
    let g0 : Public n → Bool := fun a => f0 (flags n a)
    let g1 : Public n → Bool := fun a => f1 (flags n a)
    change count n g0 + count n g1 + count n g1 + count n g1 +
        count n g1 + count n g1 + count n g1 + count n g1 =
        mass n f0 + 7 * mass n f1
    have h0 : count n g0 = mass n f0 := ih f0
    have h1 : count n g1 = mass n f1 := ih f1
    omega

def allHit : (n : Nat) → Flag n → Flag n → Bool
  | 0, _, _ => true
  | n+1, u, v => (u.1 || v.1) && allHit n u.2 v.2

def accept (n : Nat) (x : Bool) (a b : Public n) : Bool :=
  x || allHit n (flags n a) (flags n b)

theorem complete (n : Nat) (a b : Public n) : accept n true a b = true := rfl

theorem parallel (n : Nat) (x : Bool) (a b : Public (n+1)) :
    accept (n+1) x a b =
    (accept 1 x (a.1,()) (b.1,()) && accept n x a.2 b.2) := by
  cases x <;> simp [accept,allHit,flags]

-- Definition 3 at error u/d, for d > 0. A Unit prover sends nothing informative.
def RBRFor (n : Nat) (win : Bool → Public n → Public n → Bool) (u d : Nat) : Prop :=
  ∃ (start : Bool → Bool) (mid : Bool → Public n → Bool)
    (last : Bool → Public n → Public n → Bool),
    start false = true ∧
    (∀ x, start x = true → count n (fun a => !(mid x a)) * d ≤ 8^n * u) ∧
    (∀ x a, mid x a = true → count n (fun b => !(last x a b)) * d ≤ 8^n * u) ∧
    (∀ x a b, last x a b = true → win x a b = false)

abbrev RBR (n u d : Nat) := RBRFor n (accept n) u d

theorem base : RBR 1 1 8 := by
  refine ⟨fun x => !x, fun x a => !(x || decide (a.1 = 0)),
    fun x a b => !(accept 1 x a b), rfl, ?_, ?_, ?_⟩
  · intro x hx
    cases x
    · decide
    · contradiction
  · intro x a ha
    have ha' : x = false ∧ a.1 ≠ 0 := by simpa using ha
    simp [ha'.1,accept,count,eight,allHit,flags,ha'.2]
  · intro x a b h
    simpa using h

def heavy (n u d : Nat) (a : Flag n) : Bool :=
  decide (8^n * u < mass n (allHit n a) * d)

-- Every first-round history with too many successful continuations must
-- be outside the middle doomed set. Raw histories have not been identified.
theorem capacity (n u d : Nat) (h : RBR n u d) :
    mass n (heavy n u d) * d ≤ 8^n * u := by
  obtain ⟨s,m,l,h0,h1,h2,h3⟩ := h
  rw [← grouped]
  refine Nat.le_trans (Nat.mul_le_mul_right d
    (mono n _ (fun a => !(m false a)) ?_)) (h1 false h0)
  intro a ha
  by_cases hm' : m false a = true
  · exfalso
    have hle : count n (fun b => allHit n (flags n a) (flags n b)) ≤
        count n (fun b => !(l false a b)) := by
      apply mono
      intro b hb
      cases hl : l false a b with
      | false => rfl
      | true =>
        have z := h3 false a b hl
        simp [accept,hb] at z
    have k := Nat.le_trans (Nat.mul_le_mul_right d hle) (h2 false a hm')
    rw [grouped] at k
    exact (Nat.not_lt_of_ge k) (of_decide_eq_true ha)
  · simp [hm']

set_option maxHeartbeats 1000000 in
theorem tail : mass 6 (heavy 6 1 512) = 778 := by decide +kernel

theorem counter : ¬ RBR 6 1 512 := by
  intro h
  have h' := capacity 6 1 512 h
  rw [tail] at h'
  exact (by decide : ¬ (778 * 512 ≤ 8^6 * 1)) h'

-- Converse: choose all false-statement prefixes with low continuation count.
theorem criterion (n u d : Nat) :
    RBR n u d ↔ mass n (heavy n u d) * d ≤ 8^n * u := by
  refine ⟨capacity n u d, ?_⟩
  intro h
  refine ⟨fun x => !x, fun x a => !(x || heavy n u d (flags n a)),
    fun x a b => !(accept n x a b), rfl, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x = false := by simpa using hx
    subst x
    rw [← grouped] at h
    simpa using h
  · intro x a ha
    have ha' : x = false ∧ heavy n u d (flags n a) = false := by simpa using ha
    have hlow : mass n (allHit n (flags n a)) * d ≤ 8^n * u := by
      simpa [heavy] using ha'.2
    rw [← grouped] at hlow
    simpa [accept,ha'.1] using hlow
  · intro x a b h'
    simpa using h'

-- First and second public draws range over all pairs of three-bit strings.
theorem ordinary :
    eight (fun a => count 1 (accept 1 false (a,()))) = 15 := by decide +kernel

theorem base_optimal : RBR 1 1 8 ∧ ¬ RBR 1 0 8 := by
  rw [criterion,criterion]
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem six_optimal : RBR 6 778 (8^6) ∧ ¬ RBR 6 777 (8^6) := by
  rw [criterion,criterion]
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem one_more : RBR 7 1 512 := by
  rw [criterion]
  decide +kernel

theorem rescale (n u d v e : Nat) (h : RBR n u d)
    (bound : ∀ z : Nat, z * d ≤ 8^n * u → z * e ≤ 8^n * v) :
    RBR n v e := by
  obtain ⟨s,m,l,h0,h1,h2,h3⟩ := h
  exact ⟨s,m,l,h0,(fun x h' => bound _ (h1 x h')),
    (fun x a h' => bound _ (h2 x a h')),h3⟩

-- An integral threshold gives a sharp statement at all rational error budgets.
theorem sharp (n t : Nat) (yes : RBR n (t+1) (8^n)) (no : ¬RBR n t (8^n))
    (u d : Nat) (_hd : d > 0) :
    RBR n u d ↔ (t+1) * d ≤ 8^n * u := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro hlt
    apply no
    refine rescale _ _ _ _ _ h ?_
    intro z hz
    have hle : z ≤ t := by
      apply Nat.le_of_not_gt
      intro hlt'
      exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right d hlt') hz)) hlt
    rw [Nat.mul_comm (8^n) t]
    exact Nat.mul_le_mul_right _ hle
  · intro h
    refine rescale _ _ _ _ _ yes ?_
    intro z hz
    rw [Nat.mul_comm (8^n) (t+1)] at hz
    have hle := Nat.le_of_mul_le_mul_right hz (Nat.pow_pos (by decide))
    exact Nat.le_trans (Nat.mul_le_mul_right _ hle) h

theorem exactBase (u d : Nat) (hd : d > 0) :
    RBR 1 u d ↔ d ≤ 8*u := by
  simpa using sharp 1 0 base_optimal.1 base_optimal.2 u d hd

theorem exactSix (u d : Nat) (hd : d > 0) :
    RBR 6 u d ↔ 778*d ≤ 262144*u := by
  exact sharp 6 777 six_optimal.1 six_optimal.2 u d hd

set_option maxHeartbeats 3500000 in
theorem seven_optimal : RBR 7 4096 (8^7) ∧ ¬ RBR 7 4095 (8^7) := by
  rw [criterion,criterion]
  decide +kernel

theorem exactSeven (u d : Nat) (hd : d > 0) :
    RBR 7 u d ↔ 4096*d ≤ 2097152*u := by
  exact sharp 7 4095 seven_optimal.1 seven_optimal.2 u d hd

-- Any rule accepting at least all the AND-accepted paths has the same obstruction.
theorem weaker_counter (win : Bool → Public 6 → Public 6 → Bool)
    (extendsAND : ∀ x a b, accept 6 x a b = true → win x a b = true) :
    ¬ RBRFor 6 win 1 512 := by
  rintro ⟨s,m,l,h0,h1,h2,h3⟩
  apply counter
  refine ⟨s,m,l,h0,h1,h2,?_⟩
  intro x a b h
  cases he : accept 6 x a b with
  | false => rfl
  | true =>
    have ht := extendsAND x a b he
    rw [h3 x a b h] at ht
    contradiction

#print axioms weaker_counter
#print axioms exactSeven
#print axioms exactBase
#print axioms exactSix
#print axioms ordinary
#print axioms criterion
#print axioms six_optimal
#print axioms one_more

theorem check : RBR 1 1 8 ∧ ¬ RBR (3*2) 1 (8^3) := ⟨base,counter⟩
#print axioms check
#print axioms parallel
#print axioms complete
#print axioms total
end RoundCheck

import Std
/-!
# Independent uniform public coins: sharp finite RBR thresholds

The experiment is on a fixed false input, with any number of rounds.
There are q equiprobable challenge symbols per coordinate. A one-round
escape budget is m/q; the joint budget is u/d. Probabilities are compared
by cross-multiplication, without using analysis or a probability library.

The event of staying doomed is called survival. The scalar threshold is
computed backwards in the number of rounds still to play. The lower-bound
theorem quantifies over arbitrary joint Boolean predicates on *raw* histories.
-/
namespace RBRThreshold
set_option autoImplicit false

/-! ## 1. The binomial tail and the unbounded quantile -/

-- Number of words of length s with fewer than h survivors; m of q
-- possible symbols at each position cause an exit.
def tail (m q : Nat) : Nat → Nat → Nat
  | 0, h => if 0 < h then 1 else 0
  | s+1, h => m * tail m q s h + (q-m) * tail m q s (h-1)

def Fits (m q u d s h : Nat) : Prop := tail m q s h * d ≤ q^s * u

variable {m q u d s h : Nat}

theorem tail_zero (m q s : Nat) : tail m q s 0 = 0 := by
  induction s <;> simp_all [tail]

theorem tail_mono {i j : Nat} (hij : i ≤ j) (m q s : Nat) :
    tail m q s i ≤ tail m q s j := by
  induction s generalizing i j with
  | zero => simp only [tail]; split <;> split <;> omega
  | succ s ih =>
    simp only [tail]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih hij))
      (Nat.mul_le_mul_left _ (ih (Nat.sub_le_sub_right hij 1)))

theorem tail_full (hm : m ≤ q) (hs : s < h) : tail m q s h = q^s := by
  induction s generalizing h with
  | zero => simp [tail,hs]
  | succ s ih =>
    rw [tail, ih (h := h) (by omega), ih (h := h-1) (by omega), ← Nat.add_mul,
      Nat.add_sub_of_le hm,Nat.pow_succ,Nat.mul_comm]

theorem tail_bound (hm : m ≤ q) (s h : Nat) : tail m q s h ≤ q^s :=
  by
    have ht := tail_mono (Nat.le_add_left h (s+1)) m q s
    rw [tail_full hm (by omega : s < s+1+h)] at ht
    exact ht

theorem fits_mono (hm : m ≤ q) {s' : Nat} (hss : s ≤ s') (hf : Fits m q u d s h) :
    Fits m q u d s' h := by
  induction hss with
  | refl => exact hf
  | @step s _ ih =>
    unfold Fits at *
    have ha : tail m q (s+1) h ≤ tail m q s h * q := by
      rw [tail]
      calc
        _ ≤ m * tail m q s h + (q-m) * tail m q s h :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _
            (tail_mono (Nat.sub_le _ _) _ _ _)) _
        _ = _ := by rw [← Nat.add_mul,Nat.add_sub_of_le hm,Nat.mul_comm]
    calc
      _ ≤ tail m q s h * q * d := Nat.mul_le_mul_right _ ha
      _ = tail m q s h * d * q := by ac_rfl
      _ ≤ q^s * u * q := Nat.mul_le_mul_right q ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

-- An elementary decay bound, avoiding a hypothesis that the minimum exists.
private theorem geometric (hm : m < q) (z : Nat) :
    (m+1+z) * m^z ≤ (m+1) * q^z := by
  induction z with
  | zero => simp
  | succ z ih =>
    have aux : (m+1+(z+1)) * m ≤ (m+1+z) * q := by
      calc
        _ ≤ (m+1+z) * (m+1) := by
          rw [← Nat.add_assoc, Nat.add_mul, Nat.mul_add (m+1+z) m 1,
            Nat.one_mul,Nat.mul_one]
          omega
        _ ≤ _ := Nat.mul_le_mul_left _ hm
    calc
      _ = ((m+1+(z+1))*m) * m^z := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((m+1+z)*q) * m^z := Nat.mul_le_mul_right _ aux
      _ = (m+1+z) * m^z * q := by ac_rfl
      _ ≤ (m+1) * q^z * q := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]

private theorem eventually_small (hm : m < q) (v : Nat) :
    v * m^((m+1)*v) ≤ q^((m+1)*v) := by
  let z := (m+1)*v
  apply Nat.le_of_mul_le_mul_left (c := m+1) _ (by omega)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left z (m+1))) (geometric hm z)

-- Only a proof bound for the termination of quantile search, not an
-- efficient way to evaluate large examples.
def ceilingSize (m : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | h+1, d => ceilingSize m h (2*d) + (m+1)*(2*d)

theorem ceiling_fits (hm : m < q) (h d : Nat) :
    tail m q (ceilingSize m h d) h * d ≤ q^(ceilingSize m h d) := by
  induction h generalizing d with
  | zero => simp [tail_zero]
  | succ h ih =>
    let a := ceilingSize m h (2*d)
    have small (z : Nat) : tail m q (a+z) h * (2*d) ≤ q^(a+z) := by
      have f : Fits m q 1 (2*d) a h := by
        simpa only [Fits,Nat.mul_one,a] using ih (2*d)
      simpa only [Fits,Nat.mul_one] using fits_mono (Nat.le_of_lt hm) (Nat.le_add_right a z) f
    have upper (z : Nat) :
        tail m q (a+z) (h+1) * (2*d) ≤ q^(a+z) + ((2*d) * m^z) * q^a := by
      induction z with
      | zero =>
        simp only [Nat.add_zero,Nat.pow_zero,Nat.mul_one]
        rw [Nat.mul_comm (2*d) (q^a)]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (tail_bound (Nat.le_of_lt hm) _ _)) (Nat.le_add_left _ _)
      | succ z hz =>
        rw [← Nat.add_assoc,tail,Nat.add_sub_cancel,Nat.add_mul,
          Nat.mul_assoc m,Nat.mul_assoc (q-m)]
        calc
          _ ≤ m * (q^(a+z) + ((2*d) * m^z) * q^a) + (q-m)*q^(a+z) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hz) (Nat.mul_le_mul_left _ (small z))
          _ = (m+(q-m))*q^(a+z) + ((2*d) * m^(z+1)) * q^a := by
            rw [Nat.mul_add,Nat.add_mul m (q-m),Nat.pow_succ]; ac_rfl
          _ = _ := by rw [Nat.add_sub_of_le (Nat.le_of_lt hm),Nat.pow_succ q (a+z), Nat.mul_comm q]
    let z := (m+1)*(2*d)
    have aux : ((2*d)*m^z) * q^a ≤ q^(a+z) := by
      rw [Nat.pow_add,Nat.mul_comm (q^a)]
      exact Nat.mul_le_mul_right _ (eventually_small hm _)
    have hh := Nat.le_trans (upper z) (Nat.add_le_add_left aux _)
    rw [Nat.mul_comm 2 d,← Nat.mul_assoc,Nat.mul_two] at hh
    change tail m q (a+z) (h+1) * d ≤ q^(a+z)
    omega

-- Scan upward from z, using the ceiling only as fuel.
private def firstFit (m q u d h : Nat) : Nat → Nat → Nat
  | z, 0 => z
  | z, k+1 => if tail m q z h * d ≤ q^z * u then z else firstFit m q u d h (z+1) k

def quantile (m q u d h : Nat) := firstFit m q u d h 0 (ceilingSize m h d)

private theorem firstFit_good {z k : Nat} (hfit : Fits m q u d (z+k) h) :
    Fits m q u d (firstFit m q u d h z k) h := by
  induction k generalizing z with
  | zero => exact hfit
  | succ k ih =>
    rw [firstFit]
    split
    · assumption
    · apply ih; rwa [show z+1+k = z+(k+1) by omega]

private theorem firstFit_le {z k : Nat} (hz : z ≤ s) (hfit : Fits m q u d s h) :
    firstFit m q u d h z k ≤ s := by
  induction k generalizing z with
  | zero => exact hz
  | succ k ih =>
    rw [firstFit]
    split
    · exact hz
    · next hbad =>
        have hn : z ≠ s := by rintro rfl; exact hbad hfit
        exact ih (by omega)

theorem quantile_spec (hm : m < q) (hu : 0 < u) (s h : Nat) :
    quantile m q u d h ≤ s ↔ Fits m q u d s h := by
  constructor
  · intro hs
    apply fits_mono (Nat.le_of_lt hm) hs
    apply firstFit_good
    rw [Nat.zero_add]
    unfold Fits
    exact Nat.le_trans (ceiling_fits hm _ _) (Nat.le_mul_of_pos_right _ hu)
  · exact firstFit_le (Nat.zero_le _)

theorem fits_ge (hm : m < q) (hd : u < d) (hf : Fits m q u d s h) : h ≤ s := by
  apply Nat.le_of_not_gt
  intro hl
  unfold Fits at hf
  rw [tail_full (Nat.le_of_lt hm) hl] at hf
  have hq : 0 < q := by omega
  exact (Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_left hf (Nat.pow_pos hq))) hd

def need (m q u d : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => quantile m q u d (need m q u d t)

theorem need_step (hm : m < q) (hu : 0 < u) (t s : Nat) :
    need m q u d (t+1) ≤ s ↔ Fits m q u d s (need m q u d t) :=
  quantile_spec hm hu _ _

theorem need_incr (hm : m < q) (hu : 0 < u) (hd : u < d) (t : Nat) :
    need m q u d t ≤ need m q u d (t+1) :=
  fits_ge hm hd ((need_step hm hu _ _).mp (Nat.le_refl _))


/-! ## 2. Product counting from the coordinatewise condition -/

-- Vectors use nested pairs, so the independent product is a recursive sum.
def Vec (X : Type) : Nat → Type
  | 0 => Unit
  | n+1 => X × Vec X n

abbrev Draw (q n : Nat) := Vec (Fin q) n
abbrev Flags (n : Nat) := Vec Bool n
abbrev Update (q n : Nat) := Vec (Fin q → Bool) n

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumFin n (fun x => f x.castSucc) + f (Fin.last n)

def count (q : Nat) : (n : Nat) → (Draw q n → Bool) → Nat
  | 0, F => if F () then 1 else 0
  | n+1, F => sumFin q (fun x => count q n (fun v => F (x,v)))

theorem sum_mono (n : Nat) (f g : Fin n → Nat) (hfg : ∀ x, f x ≤ g x) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sumFin,sumFin]
    exact Nat.add_le_add (ih _ _ (fun i => hfg i.castSucc)) (hfg _)

theorem count_mono (q n : Nat) (F G : Draw q n → Bool)
    (hfg : ∀ x, F x = true → G x = true) : count q n F ≤ count q n G := by
  induction n with
  | zero =>
    simp only [count]
    split
    · next he => simp [hfg () he]
    · exact Nat.zero_le _
  | succ n ih =>
    rw [count,count]
    exact sum_mono _ _ _ (fun i => ih _ _ (fun v => hfg (i,v)))

theorem sum_const (q A : Nat) : sumFin q (fun _ => A) = q*A := by
  induction q with
  | zero => simp [sumFin]
  | succ q ih => simp only [sumFin,ih,Nat.succ_mul]

theorem count_all (q n : Nat) : count q n (fun _ => true) = q^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count, sum_const, ih,Nat.pow_succ,Nat.mul_comm]

def exits (f : Fin q → Bool) := sumFin q (fun i => if f i then 0 else 1)

theorem exits_le (f : Fin q → Bool) : exits f ≤ q := by
  have hs := sum_mono q (fun i => if f i then 0 else 1) (fun _ => 1)
    (by intro i; split <;> decide)
  simpa only [exits,sum_const,Nat.mul_one] using hs

theorem split_sum (f : Fin q → Bool) (A B : Nat) :
    sumFin q (fun i => if f i then B else A) = exits f * A + (q-exits f) * B := by
  induction q with
  | zero => simp [sumFin, exits]
  | succ q ih =>
    let g := fun i : Fin q => f i.castSucc
    have e := exits_le g
    change sumFin q (fun i => if g i then B else A) +
          (if f (Fin.last q) then B else A) =
      (exits g + (if f (Fin.last q) then 0 else 1)) * A +
      (q+1-(exits g + (if f (Fin.last q) then 0 else 1))) * B
    rw [ih]
    cases f (Fin.last q)
    · simp only [Bool.false_eq_true,↓reduceIte,Nat.add_sub_add_right,Nat.add_mul,Nat.one_mul]
      ac_rfl
    · simp only [↓reduceIte,Nat.add_zero,show q+1-exits g=q-exits g+1 by omega,
        Nat.add_mul,Nat.one_mul]
      ac_rfl

def alive : (n : Nat) → Flags n → Nat
  | 0, _ => 0
  | n+1, v => if v.1 then alive n v.2 + 1 else alive n v.2

def applyUpdate (q : Nat) : (n : Nat) → Update q n → Draw q n → Flags n
  | 0, _, _ => ()
  | n+1, g, c => (g.1 c.1, applyUpdate q n g.2 c.2)

theorem alive_le (n : Nat) (v : Flags n) : alive n v ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := ih v.2
    rw [alive]; split <;> omega

-- Each currently doomed coordinate may exit on at most m symbols.
-- A coordinate outside the old set has no restriction (re-entry is allowed).
def Local (m q : Nat) : (n : Nat) → Flags n → Update q n → Prop
  | 0, _, _ => True
  | n+1, v, g => exits g.1 ≤ (if v.1 then m else q) ∧ Local m q n v.2 g.2

-- The extremal case: exactly m exits, and no re-entry.
def Saturated (m q : Nat) : (n : Nat) → Flags n → Update q n → Prop
  | 0, _, _ => True
  | n+1, v, g => exits g.1 = (if v.1 then m else q) ∧ Saturated m q n v.2 g.2

theorem saturated_local (m q n : Nat) (v : Flags n) (g : Update q n)
    (hs : Saturated m q n v g) : Local m q n v g := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    rw [Saturated] at hs
    exact ⟨Nat.le_of_eq hs.1,ih _ _ hs.2⟩

def shortage (q n : Nat) (g : Update q n) (h : Nat) :=
  count q n (fun c => decide (alive n (applyUpdate q n g c) < h))

def scaled (m q n s h : Nat) := q^(n-s) * tail m q s h

theorem split_shortage (q n : Nat) (g : Update q (n+1)) (h : Nat) :
    shortage q (n+1) g h =
      exits g.1 * shortage q n g.2 h + (q-exits g.1) * shortage q n g.2 (h-1) := by
  unfold shortage
  rw [count,← split_sum]
  apply congrArg (sumFin q)
  funext i
  by_cases he : g.1 i = true
  · rw [ite_eq_left he]
    apply congrArg (count q n)
    funext c
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    simp [applyUpdate,alive,he]
    constructor <;> intro <;> omega
  · rw [ite_eq_right he]
    apply congrArg (count q n)
    funext c
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    simp [applyUpdate,alive,he]

theorem scaled_mono (m q n s h : Nat) :
    scaled m q n s (h-1) ≤ scaled m q n s h :=
  Nat.mul_le_mul_left _ (tail_mono (Nat.sub_le _ _) m q s)

theorem split_scaled (m q n : Nat) (v : Flags (n+1)) (h : Nat) :
    scaled m q (n+1) (alive (n+1) v) h =
    (if v.1 then m else q) * scaled m q n (alive n v.2) h +
      (q-(if v.1 then m else q)) * scaled m q n (alive n v.2) (h-1) := by
  have hs := alive_le n v.2
  cases hv : v.1
  · simp only [scaled,alive,hv,Bool.false_eq_true,↓reduceIte,Nat.sub_self,
      Nat.zero_mul,Nat.add_zero,show n+1-alive n v.2 = n-alive n v.2+1 by omega,
      Nat.pow_succ]
    ac_rfl
  · simp only [scaled,alive,hv,↓reduceIte,Nat.add_sub_add_right,tail,Nat.mul_add]
    ac_rfl

private theorem mix_mono {e f A B : Nat} (he : e ≤ f) (hf : f ≤ q) (hBA : B ≤ A) :
    e*A + (q-e)*B ≤ f*A + (q-f)*B := by
  have h := Nat.mul_le_mul_left (f-e) hBA
  rw [show q-e = (f-e)+(q-f) by omega, Nat.add_mul]
  rw [show f*A = e*A+(f-e)*A by rw [← Nat.add_mul, Nat.add_sub_of_le he]]
  omega

theorem product_upper (hm : m ≤ q) (n : Nat) (v : Flags n) (g : Update q n)
    (hl : Local m q n v g) (h : Nat) :
    shortage q n g h ≤ scaled m q n (alive n v) h := by
  induction n generalizing h with
  | zero =>
    cases h <;> simp [shortage,scaled,count,alive,tail]
  | succ n ih =>
    rw [Local] at hl
    rw [split_shortage,split_scaled]
    exact Nat.le_trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (ih _ _ hl.2 h))
      (Nat.mul_le_mul_left _ (ih _ _ hl.2 (h-1))))
      (mix_mono hl.1 (by split <;> omega) (scaled_mono _ _ _ _ _))

theorem product_exact (m q n : Nat) (v : Flags n) (g : Update q n)
    (hs : Saturated m q n v g) (h : Nat) :
    shortage q n g h = scaled m q n (alive n v) h := by
  induction n generalizing h with
  | zero =>
    cases h <;> simp [shortage,scaled,count,alive,tail]
  | succ n ih =>
    rw [Saturated] at hs
    rw [split_shortage,split_scaled,hs.1,ih _ _ hs.2,ih _ _ hs.2]

theorem scaled_fits (hq : 0 < q) {n : Nat} (hs : s ≤ n) :
    scaled m q n s h * d ≤ q^n * u ↔ Fits m q u d s h := by
  have eq : q^n = q^(n-s) * q^s := by rw [← Nat.pow_add,Nat.sub_add_cancel hs]
  unfold Fits scaled
  rw [eq,Nat.mul_assoc,Nat.mul_assoc]
  exact ⟨fun hl => Nat.le_of_mul_le_mul_left hl (Nat.pow_pos hq), Nat.mul_le_mul_left _⟩


/-! ## 3. Single and repeated protocols on a fixed false input

A transcript is stored in reverse chronological order. Each round appends
an arbitrary message and then its entire fresh public draw. The final
Boolean verifier can include existential acceptance over a last response.
A larger sample space or a different law is not needed in this finite model.
-/

abbrev Single (A : Type) (q : Nat) := List (A × Fin q)
abbrev Joint (A : Type) (q n : Nat) := List (Vec A n × Draw q n)

variable {A : Type} {n r : Nat}

-- D is an existential witness, not part of the verifier.
structure SingleCert (m q r : Nat) (V D : Single A q → Bool) : Prop where
  root : D [] = true
  step : ∀ H : Single A q, H.length < r → D H = true → ∀ a : A,
    exits (fun i => D ((a,i)::H)) ≤ m
  last : ∀ H : Single A q, H.length = r → D H = true → V H = false

def SingleRBR (m q r : Nat) (V : Single A q → Bool) : Prop :=
  ∃ D, SingleCert m q r V D

-- E can depend on the full message and coin vectors of all past rounds.
structure JointCert (q n r u d : Nat) (W E : Joint A q n → Bool) : Prop where
  root : E [] = true
  step : ∀ H : Joint A q n, H.length < r → E H = true → ∀ a : Vec A n,
    count q n (fun c => !(E ((a,c)::H))) * d ≤ q^n * u
  last : ∀ H : Joint A q n, H.length = r → E H = true → W H = false

def JointRBR (q n r u d : Nat) (W : Joint A q n → Bool) : Prop :=
  ∃ E, JointCert q n r u d W E

-- Projections keep the full coordinate transcripts.
def fstHistory (H : Joint A q (n+1)) : Single A q :=
  H.map (fun ac => (ac.1.1,ac.2.1))

def restHistory (H : Joint A q (n+1)) : Joint A q n :=
  H.map (fun ac => (ac.1.2,ac.2.2))

def parallel (V : Single A q → Bool) : (n : Nat) → Joint A q n → Bool
  | 0, _ => true
  | n+1, H => V (fstHistory H) && parallel V n (restHistory H)

def universal (m q n r u d : Nat) : Prop :=
  ∀ (A : Type) (V : Single A q → Bool),
    SingleRBR m q r V → JointRBR q n r u d (parallel V n)

def projected (D : Single A q → Bool) : (n : Nat) → Joint A q n → Flags n
  | 0, _ => ()
  | n+1, H => (D (fstHistory H), projected D n (restHistory H))

def updates (D : Single A q → Bool) : (n : Nat) → Joint A q n → Vec A n → Update q n
  | 0, _, _ => ()
  | n+1, H, a =>
    (fun i => D ((a.1,i)::fstHistory H), updates D n (restHistory H) a.2)

theorem projected_root {D : Single A q → Bool} (hD : D [] = true) (n : Nat) :
    alive n (projected D n []) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if D [] then alive n (projected D n []) + 1 else alive n (projected D n [])) =
      n + 1
    rw [hD,ih]; rfl

theorem projected_step (D : Single A q → Bool) (n : Nat) (H : Joint A q n)
    (a : Vec A n) (c : Draw q n) :
    projected D n ((a,c)::H) = applyUpdate q n (updates D n H a) c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (D ((a.1,c.1)::fstHistory H), projected D n ((a.2,c.2)::restHistory H)) =
      (D ((a.1,c.1)::fstHistory H), applyUpdate q n (updates D n (restHistory H) a.2) c.2)
    rw [ih]

theorem updates_local {V D : Single A q → Bool} (hc : SingleCert m q r V D)
    (n : Nat) (H : Joint A q n) (hl : H.length < r) (a : Vec A n) :
    Local m q n (projected D n H) (updates D n H a) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    rw [Local,projected,updates]
    constructor
    · change exits (fun i => D ((a.1,i)::fstHistory H)) ≤
        (if D (fstHistory H) then m else q)
      split
      · next hd => exact hc.step _ (by simpa [fstHistory] using hl) hd a.1
      · exact exits_le _
    · exact ih (restHistory H) (by simpa [restHistory] using hl) a.2

theorem parallel_rejects {V D : Single A q → Bool} (hc : SingleCert m q r V D)
    (n : Nat) (H : Joint A q n) (hl : H.length = r)
    (ha : 0 < alive n (projected D n H)) : parallel V n H = false := by
  induction n with
  | zero => simp [alive] at ha
  | succ n ih =>
    rw [parallel]
    by_cases he : D (fstHistory H) = true
    · rw [hc.last _ (by simpa [fstHistory] using hl) he]
      rfl
    · have hh : 0 < alive n (projected D n (restHistory H)) := by
        simpa [projected,alive,he] using ha
      rw [ih _ (by simpa [restHistory] using hl) hh]
      simp

-- Count the event that the next transcript has too few doomed coordinates.
theorem projected_count (D : Single A q → Bool) (n : Nat) (H : Joint A q n)
    (a : Vec A n) (h : Nat) :
    count q n (fun c => decide (alive n (projected D n ((a,c)::H)) < h)) =
      shortage q n (updates D n H a) h := by
  unfold shortage
  apply congrArg (count q n)
  funext c
  rw [projected_step]

/-! ## 4. Universal sufficient condition -/

theorem forward (hm : m < q) (hu : 0 < u) (hn : need m q u d r ≤ n) :
    universal m q n r u d := by
  rintro A V ⟨D,hc⟩
  let E : Joint A q n → Bool :=
    fun H => decide (need m q u d (r-H.length) ≤ alive n (projected D n H))
  refine ⟨E, ?_, ?_, ?_⟩
  · unfold E
    rw [decide_eq_true_eq,projected_root hc.root]
    exact hn
  · intro H hl he a
    let t := r-(H.length+1)
    have ht : r-H.length = t+1 := by unfold t; omega
    have hs : Fits m q u d (alive n (projected D n H)) (need m q u d t) := by
      unfold E at he
      rw [decide_eq_true_eq,ht] at he
      exact (need_step hm hu _ _).mp he
    have hs' := (scaled_fits (by omega : 0 < q) (alive_le n (projected D n H))).mpr hs
    have low := product_upper (Nat.le_of_lt hm) _ _ _ (updates_local hc n H hl a)
      (need m q u d t)
    have est : count q n (fun c => !(E ((a,c)::H))) =
        shortage q n (updates D n H a) (need m q u d t) := by
      rw [← projected_count]
      apply congrArg (count q n)
      funext c
      apply Bool.eq_iff_iff.mpr
      simp [E,t,Nat.not_le]
    rw [est]
    exact Nat.le_trans (Nat.mul_le_mul_right _ low) hs'
  · intro H hl he
    unfold E at he
    rw [decide_eq_true_eq,hl,Nat.sub_self,need] at he
    exact parallel_rejects hc _ _ hl he

/-! ## 5. The extremal protocol and arbitrary joint predicates -/

-- The message is Unit. A coordinate is pending until a symbol below m
-- appears. Its verifier on a false input accepts iff no longer pending.
def pending (m q : Nat) : Single Unit q → Bool
  | [] => true
  | (_,i)::H => pending m q H && decide (m ≤ i.val)

def marked (m q : Nat) (H : Single Unit q) := !(pending m q H)

theorem exits_ge (hm : m ≤ q) :
    exits (fun i : Fin q => decide (m ≤ i.val)) = m := by
  induction q with
  | zero => simp [exits,sumFin,show m = 0 by omega]
  | succ q ih =>
    change exits (fun i : Fin q => decide (m ≤ i.val)) +
      (if decide (m ≤ q) then 0 else 1) = m
    by_cases he : m ≤ q
    · rw [ih he]
      simp [he]
    · have hf : (fun i : Fin q => decide (m ≤ i.val)) = (fun _ => false) := by
        funext i
        have hi := i.isLt
        simp [show ¬ m ≤ i.val by omega]
      rw [hf]
      simp [exits,sum_const,he]
      omega

theorem pending_step (hm : m ≤ q) (H : Single Unit q) (a : Unit) :
    exits (fun i => pending m q ((a,i)::H)) = (if pending m q H then m else q) := by
  cases he : pending m q H
  · simp [pending,he,exits,sum_const]
  · simpa [pending,he] using exits_ge hm

theorem marked_base (hm : m ≤ q) (r : Nat) : SingleRBR m q r (marked m q) := by
  refine ⟨pending m q, rfl, ?_, ?_⟩
  · intro H _ he a
    rw [pending_step hm,he]
    exact Nat.le_refl _
  · intro H _ he
    simp [marked,he]

theorem pending_saturated (hm : m ≤ q) (n : Nat) (H : Joint Unit q n)
    (a : Vec Unit n) :
    Saturated m q n (projected (pending m q) n H) (updates (pending m q) n H a) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    exact ⟨pending_step hm (fstHistory H) a.1,ih (restHistory H) a.2⟩

theorem marked_accepts (m q n : Nat) (H : Joint Unit q n)
    (hz : alive n (projected (pending m q) n H) = 0) :
    parallel (marked m q) n H = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parallel]
    cases he : pending m q (fstHistory H)
    · have hrest : alive n (projected (pending m q) n (restHistory H)) = 0 := by
        simpa [projected,alive,he] using hz
      rw [ih _ hrest]
      simp [marked,he]
    · simp [projected,alive,he] at hz

def unitMessage : (n : Nat) → Vec Unit n
  | 0 => ()
  | n+1 => ((),unitMessage n)

-- It suffices that W accepts all the complete transcripts accepted by AND.
def ExtendsAND (m q n r : Nat) (W : Joint Unit q n → Bool) : Prop :=
  ∀ H : Joint Unit q n, H.length = r → parallel (marked m q) n H = true → W H = true

-- Pointwise necessity. No symmetry, monotonicity, or Markov condition on E.
theorem reverse_history (hm : m < q) (hu : 0 < u) {W E : Joint Unit q n → Bool}
    (hw : ExtendsAND m q n r W) (hc : JointCert q n r u d W E)
    (t : Nat) (H : Joint Unit q n) (hl : H.length + t = r) (he : E H = true) :
    need m q u d t ≤ alive n (projected (pending m q) n H) := by
  induction t generalizing H with
  | zero =>
    rw [need]
    apply Nat.le_of_not_gt
    intro hbad
    have hz : alive n (projected (pending m q) n H) = 0 := by omega
    have hwins := hw H hl (marked_accepts _ _ _ H hz)
    rw [hc.last H hl he] at hwins
    contradiction
  | succ t ih =>
    let a := unitMessage n
    let D := pending m q
    have low : count q n (fun c => decide (alive n (projected D n ((a,c)::H)) <
        need m q u d t)) ≤ count q n (fun c => !(E ((a,c)::H))) := by
      apply count_mono
      intro c hh
      cases hx : E ((a,c)::H) with
      | false => rfl
      | true =>
        have hn := ih ((a,c)::H) (by simp only [List.length_cons]; omega) hx
        exact False.elim ((Nat.not_lt_of_ge hn) (of_decide_eq_true hh))
    rw [projected_count,product_exact _ _ _ _ _
      (pending_saturated (Nat.le_of_lt hm) n H a)] at low
    apply (need_step hm hu _ _).mpr
    apply (scaled_fits (by omega : 0 < q) (alive_le n (projected D n H))).mp
    exact Nat.le_trans (Nat.mul_le_mul_right _ low) (hc.step H (by omega) he a)

theorem converse (hm : m < q) (hu : 0 < u) {W : Joint Unit q n → Bool}
    (hw : ExtendsAND m q n r W) (hj : JointRBR q n r u d W) :
    need m q u d r ≤ n := by
  obtain ⟨E,hc⟩ := hj
  have hl := reverse_history hm hu hw hc r [] (Nat.zero_add r) hc.root
  rwa [projected_root (D := pending m q) rfl n] at hl

theorem marked_iff (hm : m < q) (hu : 0 < u) (n r d : Nat) :
    JointRBR q n r u d (parallel (marked m q) n) ↔ need m q u d r ≤ n :=
  ⟨converse hm hu (fun _ _ h => h),
    fun hn => forward hm hu hn Unit _ (marked_base (Nat.le_of_lt hm) r)⟩

-- Main result. Mathematically we use u < d and n,r > 0; the count
-- equivalence itself requires only m < q and u > 0.
theorem uniform_threshold (hm : m < q) (hu : 0 < u) (n r d : Nat) :
    universal m q n r u d ↔ need m q u d r ≤ n :=
  ⟨fun h => (marked_iff hm hu n r d).mp (h Unit _ (marked_base (Nat.le_of_lt hm) r)),
    forward hm hu⟩

/-! ## 6. Equivalent finite schedule test and one-copy optimality -/

-- A budget-level formulation of the finite min-max, not a theorem about
-- the topology or continuity of a real-valued supremum.
structure Schedule (m q n r u d : Nat) (f : Nat → Nat) : Prop where
  start : f 0 = 1
  finish : f r = n
  step : ∀ t, t < r → f t ≤ f (t+1) ∧ Fits m q u d (f (t+1)) (f t)

theorem schedule_iff (hm : m < q) (hu : 0 < u) (hd : u < d) (hr : 0 < r) (n : Nat) :
    universal m q n r u d ↔ ∃ f, Schedule m q n r u d f := by
  rw [uniform_threshold hm hu]
  constructor
  · intro hn
    let f := fun i => if i = r then n else need m q u d i
    refine ⟨f, ?_, ?_, ?_⟩
    · simp [f, Nat.ne_of_lt hr, need]
    · simp [f]
    · intro t ht
      have he : f t = need m q u d t := ite_eq_right (Nat.ne_of_lt ht)
      have hs : need m q u d (t+1) ≤ f (t+1) := by
        unfold f; split
        · next h => rw [h]; exact hn
        · exact Nat.le_refl _
      rw [he]
      exact ⟨Nat.le_trans (need_incr hm hu hd _) hs,(need_step hm hu _ _).mp hs⟩
  · rintro ⟨f,hf⟩
    have bound (t : Nat) (ht : t ≤ r) : need m q u d t ≤ f t := by
      induction t with
      | zero => simp [need,hf.start]
      | succ t ih =>
        apply (need_step hm hu _ _).mpr
        have hw := (hf.step t ht).2
        exact Nat.le_trans (Nat.mul_le_mul_right _
          (tail_mono (ih (by omega)) m q _)) hw
    rw [← hf.finish]
    exact bound _ (Nat.le_refl _)

theorem marked_single (hm : m < q) (hu : 0 < u) (hd : u < d) (hr : 0 < r) :
    JointRBR q 1 r u d (parallel (marked m q) 1) ↔ m*d ≤ q*u := by
  rw [marked_iff hm hu]
  have h1 : Fits m q u d 1 1 ↔ m*d ≤ q*u := by simp [Fits,tail]
  constructor
  · intro hn
    have hh : need m q u d 1 ≤ need m q u d r := by
      clear hn
      induction hr with
      | refl => exact Nat.le_refl _
      | step _ ih => exact Nat.le_trans ih (need_incr hm hu hd _)
    exact h1.mp ((need_step hm hu 0 1).mp (Nat.le_trans hh hn))
  · intro hb
    have hgen (t : Nat) : need m q u d t ≤ 1 := by
      induction t with
      | zero => exact Nat.le_refl _
      | succ t ih =>
        apply (need_step hm hu _ _).mpr
        exact Nat.le_trans (Nat.mul_le_mul_right _ (tail_mono ih m q _)) (h1.mpr hb)
    exact hgen r

#print axioms ceiling_fits
#print axioms quantile_spec
#print axioms need_incr
#print axioms product_upper
#print axioms product_exact
#print axioms forward
#print axioms marked_base
#print axioms reverse_history
#print axioms converse
#print axioms marked_iff
#print axioms uniform_threshold
#print axioms schedule_iff
#print axioms marked_single

end RBRThreshold

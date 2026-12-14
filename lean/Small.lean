import Lower
/-!
# Small ordinary-error endpoint

A continuation score with t rounds left is measured in units of 1 / q^t.
It only needs to upper bound the number of accepting continuations for
every choice of message. On a finite message tree the optimal score is
obtained by setting leaf scores to acceptance indicators and taking the
maximum of the child sums over messages. We start with the upper-bound
certificate, so a choice of maximizer is not needed in the forward proof.
-/
namespace RBRThreshold.Small
set_option autoImplicit false

variable {A : Type} {q m n r u d : Nat}
variable {V : Single A q → Bool} {score : Single A q → Nat}

/-- An upper certificate on the single-copy ordinary acceptance counts. -/
structure Score (q r : Nat) (V : Single A q → Bool) (score : Single A q → Nat) : Prop where
  step : ∀ H : Single A q, H.length < r → ∀ a : A,
    sumFin q (fun i => score ((a,i)::H)) ≤ score H
  last : ∀ H : Single A q, H.length = r → V H = true → 1 ≤ score H

def product (score : Single A q → Nat) : (n : Nat) → Joint A q n → Nat
  | 0, _ => 1
  | n+1, H => score (fstHistory H) * product score n (restHistory H)

def sumDraw (q : Nat) : (n : Nat) → (Draw q n → Nat) → Nat
  | 0, X => X ()
  | n+1, X => sumFin q (fun i => sumDraw q n (fun v => X (i,v)))

theorem sum_right (q c : Nat) (f : Fin q → Nat) :
    sumFin q (fun i => f i * c) = sumFin q f * c := by
  induction q with
  | zero => simp [sumFin]
  | succ q ih => rw [sumFin,sumFin,ih,Nat.add_mul]

theorem sum_left (q c : Nat) (f : Fin q → Nat) :
    sumFin q (fun i => c * f i) = c * sumFin q f := by
  simp only [Nat.mul_comm c, sum_right]

theorem sum_draw_left (q n c : Nat) (X : Draw q n → Nat) :
    sumDraw q n (fun v => c * X v) = c * sumDraw q n X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumDraw,sumDraw]
    have he : (fun i : Fin q => sumDraw q n (fun v => c*X (i,v))) =
        (fun i => c*sumDraw q n (fun v => X (i,v))) := funext (fun i => ih _)
    rw [he,sum_left]

theorem product_root (score : Single A q → Nat) (n : Nat) :
    product score n [] = score [] ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change score [] * product score n [] = _
    rw [ih,Nat.pow_succ,Nat.mul_comm]

-- The conditional child sum of the product is bounded by its current
-- value, for every joint message, including history-dependent choices.
theorem product_step (hs : Score q r V score) (n : Nat) (H : Joint A q n)
    (hl : H.length < r) (a : Vec A n) :
    sumDraw q n (fun c => product score n ((a,c)::H)) ≤ product score n H := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    let f : Fin q → Nat := fun i => score ((a.1,i)::fstHistory H)
    let X : Draw q n → Nat := fun v => product score n ((a.2,v)::restHistory H)
    change sumFin q (fun i => sumDraw q n (fun v => f i * X v)) ≤
      score (fstHistory H) * product score n (restHistory H)
    have he : (fun i => sumDraw q n (fun v => f i * X v)) =
        (fun i => f i * sumDraw q n X) := funext (fun i => sum_draw_left q n (f i) X)
    rw [he,sum_right]
    exact Nat.mul_le_mul
      (hs.step _ (by simpa [fstHistory] using hl) a.1)
      (ih _ (by simpa [restHistory] using hl) a.2)

theorem product_last (hs : Score q r V score) (n : Nat) (H : Joint A q n)
    (hl : H.length = r) (ha : parallel V n H = true) : 0 < product score n H := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [parallel,Bool.and_eq_true] at ha
    rw [product]
    exact Nat.mul_pos
      (hs.last _ (by simpa [fstHistory] using hl) ha.1)
      (ih _ (by simpa [restHistory] using hl) ha.2)

-- Markov's inequality, in integer units and without division.
theorem markov (q n : Nat) (F : Draw q n → Bool) (X : Draw q n → Nat) (z : Nat)
    (hz : ∀ c, F c = true → z ≤ X c) : count q n F * z ≤ sumDraw q n X := by
  induction n with
  | zero =>
    rw [count,sumDraw]
    split
    · next hc => simpa using hz () hc
    · simp
  | succ n ih =>
    rw [count,sumDraw,← sum_right]
    exact sum_mono q _ _ (fun i => ih _ _ (fun v => hz (i,v)))

-- At an internal node keep the histories whose product score is at most
-- (m^n)^t, t = rounds remaining; at a leaf keep just score zero.
def doomed (score : Single A q → Nat) (m n r : Nat) (H : Joint A q n) : Bool :=
  if H.length = r then decide (product score n H = 0)
  else decide (product score n H ≤ (m^n)^(r-H.length))

private theorem outside (H : Joint A q n) (ho : !(doomed score m n r H) = true) :
    max 1 ((m^n)^(r-H.length)) ≤ product score n H := by
  unfold doomed at ho
  split at ho
  · next he =>
    have hn : product score n H ≠ 0 := by simpa using ho
    rw [he,Nat.sub_self,Nat.pow_zero,Nat.max_self]
    exact Nat.pos_of_ne_zero hn
  · have hh : (m^n)^(r-H.length) < product score n H := by simpa using ho
    exact Nat.max_le.mpr ⟨by omega, Nat.le_of_lt hh⟩

/-- If the ordinary error is certified at most (m/q)^r, the AND error
    is at most (m/q)^n. Only a score upper certificate is needed. -/
theorem small_upper (hr : 0 < r) (hs : Score q r V score) (hb : score [] ≤ m^r)
    (hbudget : m^n*d ≤ q^n*u) : JointRBR q n r u d (parallel V n) := by
  refine ⟨doomed score m n r, ?_, ?_, ?_⟩
  · have hprod : product score n [] ≤ (m^n)^r := by
      rw [product_root,← Nat.pow_mul,Nat.mul_comm n r,Nat.pow_mul]
      exact Nat.pow_le_pow_left hb n
    simpa [doomed,Nat.ne_of_lt hr] using hprod
  · intro H hl hd a
    have hscore : product score n H ≤ (m^n)^(r-H.length) := by
      simpa [doomed,Nat.ne_of_lt hl] using hd
    let t := r-(H.length+1)
    let z := max 1 ((m^n)^t)
    let F : Draw q n → Bool := fun c => !(doomed score m n r ((a,c)::H))
    let X : Draw q n → Nat := fun c => product score n ((a,c)::H)
    have hz : 0 < z := Nat.le_max_left _ _
    have hbound : count q n F * z ≤ m^n * z := by
      calc
        _ ≤ sumDraw q n X := markov q n F X z (fun c => outside ((a,c)::H))
        _ ≤ product score n H := product_step hs n H hl a
        _ ≤ (m^n)^(r-H.length) := hscore
        _ = m^n * (m^n)^t := by
          rw [show r-H.length = t+1 by unfold t; omega,Nat.pow_succ,Nat.mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_right hbound hz)) hbudget
  · intro H hl hd
    have hh : product score n H = 0 := by simpa [doomed,hl] using hd
    cases he : parallel V n H with
    | false => rfl
    | true =>
      have hx := product_last hs n H hl he
      rw [hh] at hx
      contradiction

/-- If the exact single optimum is m/q > 0 (a strictly smaller single
    budget is impossible), the score bound pins down every joint budget.
    Finiteness of the message alphabet is used only for the lower bound. -/
theorem small_iff {messages : List A} (covers : ∀ a : A, a ∈ messages)
    (hr : 0 < r) (hm : 0 < m) (hs : Score q r V score) (hb : score [] ≤ m^r)
    (base : ¬ SingleRBR (m-1) q r V) (n u d : Nat) :
    JointRBR q n r u d (parallel V n) ↔ m^n*d ≤ q^n*u := by
  refine ⟨?_, small_upper hr hs hb⟩
  intro hj
  apply Nat.le_of_not_gt
  intro hlt
  apply product_floor covers base _ hj
  rwa [Nat.sub_add_cancel hm]

/-! ## Canonical finite-tree score

The ordinary value is specified recursively as a maximum of child sums.
A missing choice (empty message list) has maximum zero. For a nonempty
finite alphabet this is the usual ordinary optimal value in word counts.
-/

def optimum (messages : List A) (V : Single A q → Bool) : Nat → Single A q → Nat
  | 0, H => if V H then 1 else 0
  | t+1, H => messages.foldr (fun a z =>
      max (sumFin q (fun i => optimum messages V t ((a,i)::H))) z) 0

private theorem le_fold_max {messages : List A} (f : A → Nat) {a : A} (ha : a ∈ messages) :
    f a ≤ messages.foldr (fun x z => max (f x) z) 0 := by
  induction messages with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.foldr_cons]
    cases List.mem_cons.mp ha with
    | inl h => subst x; exact Nat.le_max_left _ _
    | inr h => exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem optimum_score {messages : List A} (covers : ∀ a : A, a ∈ messages)
    (V : Single A q → Bool) (r : Nat) :
    Score q r V (fun H => optimum messages V (r-H.length) H) := by
  constructor
  · intro H hl a
    let t := r-(H.length+1)
    have ht : r-H.length = t+1 := by unfold t; omega
    change sumFin q (fun i => optimum messages V t ((a,i)::H)) ≤
      optimum messages V (r-H.length) H
    rw [ht,optimum]
    exact le_fold_max (fun x => sumFin q (fun i => optimum messages V t ((x,i)::H))) (covers a)
  · intro H hl hv
    simp [hl,optimum,hv]

/-- Fully specified low endpoint in finite word counts. -/
theorem optimum_iff {messages : List A} (covers : ∀ a : A, a ∈ messages)
    (hr : 0 < r) (hm : 0 < m) (hb : optimum messages V r [] ≤ m^r)
    (base : ¬ SingleRBR (m-1) q r V) (n u d : Nat) :
    JointRBR q n r u d (parallel V n) ↔ m^n*d ≤ q^n*u :=
  small_iff covers hr hm (optimum_score covers V r) hb base n u d

-- The all-bad argument also gives the lower bound on ordinary error
-- itself, before any copies are taken.
theorem bad_score {messages : List A} (hs : Score q r V score) (t : Nat)
    (H : Single A q) (hl : H.length + t = r) (hb : bad messages m V t H = true) :
    (m+1)^t ≤ score H := by
  induction t generalizing H with
  | zero => exact hs.last H hl hb
  | succ t ih =>
    rw [bad,List.any_eq_true] at hb
    obtain ⟨a,_,ha⟩ := hb
    let f := fun i : Fin q => bad messages m V t ((a,i)::H)
    have he : m+1 ≤ exits (fun i => !(f i)) := of_decide_eq_true ha
    calc
      _ ≤ exits (fun i => !(f i)) * (m+1)^t + (q-exits (fun i => !(f i))) * 0 := by
        rw [Nat.mul_zero,Nat.add_zero,Nat.pow_succ,Nat.mul_comm]
        exact Nat.mul_le_mul_right _ he
      _ = sumFin q (fun i => if !(f i) then 0 else (m+1)^t) := (split_sum _ _ _).symm
      _ ≤ sumFin q (fun i => score ((a,i)::H)) := by
        apply sum_mono
        intro i
        cases hi : f i with
        | false => exact Nat.zero_le _
        | true => exact ih ((a,i)::H) (by simp only [List.length_cons]; omega) hi
      _ ≤ score H := hs.step H (by omega) a

/-- For single-copy optimum at least m/q, ordinary error is ≥ (m/q)^r. -/
theorem ordinary_lower {messages : List A} (covers : ∀ a : A, a ∈ messages)
    (hm : 0 < m) (base : ¬ SingleRBR (m-1) q r V) :
    m^r ≤ optimum messages V r [] := by
  cases hb : bad messages (m-1) V r [] with
  | false => exact False.elim (base (cert_of_good_root covers hb))
  | true =>
    have h := bad_score (optimum_score covers V r) r [] (Nat.zero_add r) hb
    rwa [Nat.sub_add_cancel hm] at h

#print axioms product_step
#print axioms markov
#print axioms small_upper
#print axioms small_iff
#print axioms optimum_score
#print axioms optimum_iff
#print axioms ordinary_lower

end RBRThreshold.Small

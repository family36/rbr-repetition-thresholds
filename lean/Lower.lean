import General
/-!
# A protocol-specific product lower bound

For a fixed false input and a finite message alphabet, enumerate all
messages in a list. No particular ordering, size or uniqueness is needed.
If the optimum in a single q-symbol tree is greater than m/q, the optimum
for n independent AND copies is at least ((m+1)/q)^n. Since every
one-step count is an integer, this is precisely the product lower bound
when m+1 is the numerator of the optimum over denominator q.
-/
namespace RBRThreshold
set_option autoImplicit false
variable {A : Type} {q m r n u d : Nat}

-- State with t rounds left. At t=0 the verifier itself determines the label.
def bad (messages : List A) (m : Nat) (V : Single A q → Bool) :
    Nat → Single A q → Bool
  | 0, H => V H
  | t+1, H => messages.any (fun a =>
      decide (m < exits (fun i => !(bad messages m V t ((a,i)::H)))))

variable {messages : List A} {V : Single A q → Bool}

theorem cert_of_good_root (covers : ∀ a : A, a ∈ messages)
    (hr : bad messages m V r [] = false) : SingleRBR m q r V := by
  let D : Single A q → Bool := fun H => !(bad messages m V (r-H.length) H)
  refine ⟨D, ?_, ?_, ?_⟩
  · simp [D,hr]
  · intro H hl hd a
    let t := r-(H.length+1)
    have ht : r-H.length = t+1 := by unfold t; omega
    have hv : bad messages m V (t+1) H = false := by
      simpa [D,ht] using hd
    change exits (fun i => !(bad messages m V t ((a,i)::H))) ≤ m
    apply Nat.le_of_not_gt
    intro hbig
    have hx : bad messages m V (t+1) H = true := by
      rw [bad,List.any_eq_true]
      exact ⟨a,covers a,decide_eq_true hbig⟩
    rw [hv] at hx
    contradiction
  · intro H hl hd
    simpa [D,hl,bad] using hd

-- Every all-bad vector admits a joint message with at least (m+1)^n
-- all-bad successors. The full history, not a tuple of labels, is passed on.
theorem many_bad (n t : Nat) (H : Joint A q n)
    (hb : parallel (bad messages m V (t+1)) n H = true) :
    ∃ a : Vec A n, (m+1)^n ≤ count q n
      (fun c => parallel (bad messages m V t) n ((a,c)::H)) := by
  induction n with
  | zero => exact ⟨(), Nat.le_refl _⟩
  | succ n ih =>
    rw [parallel,Bool.and_eq_true] at hb
    have hfst := hb.1
    rw [bad,List.any_eq_true] at hfst
    obtain ⟨a,_,ha⟩ := hfst
    obtain ⟨as,hs⟩ := ih (restHistory H) hb.2
    let f := fun i : Fin q => bad messages m V t ((a,i)::fstHistory H)
    have he : m+1 ≤ exits (fun i => !(f i)) := of_decide_eq_true ha
    refine ⟨(a,as), ?_⟩
    rw [count]
    calc
      _ ≤ exits (fun i => !(f i)) * (m+1)^n + (q-exits (fun i => !(f i))) * 0 := by
        rw [Nat.mul_zero,Nat.add_zero,Nat.pow_succ,Nat.mul_comm]
        exact Nat.mul_le_mul_right _ he
      _ = sumFin q (fun i => if !(f i) then 0 else (m+1)^n) := (split_sum _ _ _).symm
      _ ≤ _ := by
        apply sum_mono
        intro i
        cases hi : f i with
        | false => exact Nat.zero_le _
        | true =>
          change (m+1)^n ≤ count q n (fun cs =>
            f i && parallel (bad messages m V t) n ((as,cs)::restHistory H))
          simpa only [hi,Bool.true_and] using hs

-- No joint certificate under the product budget contains an all-bad state.
theorem all_bad_excluded {E : Joint A q n → Bool}
    (hc : JointCert q n r u d (parallel V n) E)
    (hlt : q^n*u < (m+1)^n*d) (t : Nat) (H : Joint A q n)
    (hl : H.length + t = r) (he : E H = true) :
    parallel (bad messages m V t) n H = false := by
  induction t generalizing H with
  | zero =>
    have eb : bad messages m V 0 = V := by funext v; rfl
    rw [eb]
    exact hc.last _ hl he
  | succ t ih =>
    cases hb : parallel (bad messages m V (t+1)) n H with
    | false => rfl
    | true =>
      obtain ⟨a,ha⟩ := many_bad _ _ _ hb
      have bound : (m+1)^n ≤ count q n (fun c => !(E ((a,c)::H))) := by
        apply Nat.le_trans ha
        apply count_mono
        intro c hw
        cases hh : E ((a,c)::H) with
        | false => rfl
        | true =>
          have hn := ih ((a,c)::H) (by simp only [List.length_cons]; omega) hh
          rw [hn] at hw
          contradiction
      exact False.elim (Nat.not_lt_of_ge
        (Nat.le_trans (Nat.mul_le_mul_right _ bound) (hc.step H (by omega) he a)) hlt)

private theorem all_bad_root (hb : bad messages m V r [] = true) (n : Nat) :
    parallel (bad messages m V r) n [] = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parallel]
    change (bad messages m V r [] && parallel (bad messages m V r) n []) = true
    rw [hb,ih]; rfl

/-- At a finite alphabet, absence of a single certificate of error m/q
    precludes a joint certificate of error strictly less than ((m+1)/q)^n. -/
theorem product_floor (covers : ∀ a : A, a ∈ messages)
    (base : ¬ SingleRBR m q r V) (hlt : q^n*u < (m+1)^n*d) :
    ¬ JointRBR q n r u d (parallel V n) := by
  rintro ⟨E,hc⟩
  have hx := all_bad_excluded (messages := messages) hc hlt r [] (Nat.zero_add r) hc.root
  cases hb : bad messages m V r [] with
  | false => exact base (cert_of_good_root covers hb)
  | true =>
    rw [all_bad_root hb] at hx
    contradiction

#print axioms cert_of_good_root
#print axioms many_bad
#print axioms all_bad_excluded
#print axioms product_floor
end RBRThreshold

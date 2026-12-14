import General
/-!
# The exact boundary at k*r copies

All probabilities use the integer convention of General. In particular,
Fits m q (m^k) (q^k) (k*r) (k*(r-1)) compares Pr[Bin(k*r,m/q) ≥ k+1]
with (m/q)^k for r ≥ 1. The proof uses no division or approximation.
-/
namespace RBRThreshold
set_option autoImplicit false

variable {m q u d k r s h : Nat}

theorem tail_one (m q s : Nat) : tail m q s 1 = m^s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [tail,tail_zero,ih,Nat.pow_succ, Nat.mul_comm]

private theorem fits_lower_cut {h' : Nat} (hh : h' ≤ h)
    (hf : Fits m q u d s h) : Fits m q u d s h' :=
  Nat.le_trans (Nat.mul_le_mul_right _ (tail_mono hh _ _ _)) hf

-- Appending coordinates without increasing the allowed number of losses
-- can only make the test harder.
private theorem diag (hm : m ≤ q) (s h : Nat) :
    q * tail m q s h ≤ tail m q (s+1) (h+1) := by
  rw [tail,Nat.add_sub_cancel]
  calc
    _ = m * tail m q s h + (q-m) * tail m q s h := by
      rw [← Nat.add_mul,Nat.add_sub_of_le hm]
    _ ≤ _ := Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (tail_mono (Nat.le_succ h) _ _ _)) _

private theorem fits_diag_down (hm : m < q) (z : Nat)
    (hf : Fits m q u d (s+z) (h+z)) : Fits m q u d s h := by
  induction z with
  | zero => exact hf
  | succ z ih =>
    apply ih
    unfold Fits at *
    apply Nat.le_of_mul_le_mul_left (c := q) _ (by omega)
    calc
      _ = q * tail m q (s+z) (h+z) * d := by rw [Nat.mul_assoc]
      _ ≤ tail m q (s+(z+1)) (h+(z+1)) * d :=
        Nat.mul_le_mul_right _ (diag (Nat.le_of_lt hm) _ _)
      _ ≤ q^(s+(z+1)) * u := hf
      _ = _ := by rw [← Nat.add_assoc, Nat.pow_succ]; ac_rfl

-- Exactly k losses in k trials have mass (m/q)^k; allowing one more
-- trial makes the probability of at least k losses strictly larger.
private theorem strict_diag (hm : m < q) (hp : 0 < m) (hk : 0 < k) :
    ¬ Fits m q (m^k) (q^k) (k+1) 2 := by
  have htwo : tail m q k 1 < tail m q k 2 := by
    cases k with
    | zero => omega
    | succ j =>
      rw [tail_one, Nat.pow_succ, tail, show 2-1 = 1 by rfl, tail_one]
      have hi : m^j ≤ tail m q j 2 := by
        rw [← tail_one m q j]; exact tail_mono (by decide) _ _ _
      have hpos : 0 < (q-m) * m^j := Nat.mul_pos (by omega) (Nat.pow_pos hp)
      rw [Nat.mul_comm (m^j) m]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m hi) (Nat.lt_add_of_pos_right hpos)
  have hlt : q * m^k < tail m q (k+1) 2 := by
    rw [tail, show 2-1 = 1 by rfl]
    calc
      _ = m * tail m q k 1 + (q-m) * tail m q k 1 := by
        rw [← Nat.add_mul,Nat.add_sub_of_le (Nat.le_of_lt hm),tail_one]
      _ < _ := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left htwo hp) _
  intro hf
  have hq : 0 < q := by omega
  have hu := Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos hq (n := k))
  apply Nat.not_lt_of_ge hf
  rw [Nat.pow_succ q k]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hu

private theorem first_cut (hm : m < q) (hp : 0 < m) (hk : 0 < k) :
    need m q (m^k) (q^k) 1 = k := by
  have hu : 0 < m^k := Nat.pow_pos hp
  apply Nat.le_antisymm
  · rw [need_step hm hu 0, need,Fits,tail_one,Nat.mul_comm]
    exact Nat.le_refl _
  · cases k with
    | zero => omega
    | succ j =>
      apply Nat.lt_of_not_ge
      intro hf
      have h := (need_step hm hu 0 j).mp hf
      rw [need,Fits,tail_one, Nat.pow_succ q j, Nat.pow_succ m j] at h
      have hpos : 0 < m^j * q^j := Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos (by omega))
      have ht := Nat.mul_lt_mul_of_pos_left hm hpos
      exact (Nat.not_lt_of_ge h) (by
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ht)

-- A successful schedule must allocate at least k new copies at every step.
theorem need_mul_lower (hm : m < q) (hp : 0 < m) (hk : 2 ≤ k) (r : Nat) :
    k*r ≤ need m q (m^k) (q^k) r := by
  have hu : 0 < m^k := Nat.pow_pos hp
  induction r with
  | zero => simp
  | succ t ih =>
    by_cases ht : t = 0
    · subst t; rw [Nat.zero_add,first_cut hm hp (by omega),Nat.mul_one]; exact Nat.le_refl _
    have hkt : 2 ≤ k*t := Nat.le_trans hk (Nat.le_mul_of_pos_right k (by omega))
    let z := k*t - 2
    have hz : k*t = 2+z := by unfold z; omega
    rw [Nat.mul_succ, hz, show 2+z+k = (k+1+z)+1 by omega]
    apply Nat.lt_of_not_ge
    intro hbad
    have hf := (need_step hm hu t _).mp hbad
    have hsmall := fits_lower_cut (Nat.le_trans (Nat.le_of_eq hz.symm) ih) hf
    exact strict_diag hm hp (by omega : 0 < k) (fits_diag_down hm z hsmall)

/-- The quantile recursion at k*r copies is equivalent to just one tail test. -/
theorem power_cut (hm : m < q) (hp : 0 < m) (hk : 2 ≤ k) (hr : 0 < r) :
    need m q (m^k) (q^k) r ≤ k*r ↔
      Fits m q (m^k) (q^k) (k*r) (k*(r-1)) := by
  have hu : 0 < m^k := Nat.pow_pos hp
  cases r with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hr)
  | succ t =>
    rw [Nat.add_sub_cancel]
    constructor
    · intro hf
      exact fits_lower_cut (need_mul_lower hm hp hk t) ((need_step hm hu t _).mp hf)
    · clear hr
      induction t with
      | zero =>
        intro _
        rw [first_cut hm hp (by omega), Nat.mul_one]
        exact Nat.le_refl _
      | succ t ih =>
        intro hf
        have hprev : Fits m q (m^k) (q^k) (k*(t+1)) (k*t) := by
          apply fits_diag_down hm k
          rwa [← Nat.mul_succ,← Nat.mul_succ]
        exact (need_step hm hu (t+1) _).mpr (fits_lower_cut (ih hprev) hf)

/-- No strictly smaller positive rational budget works at k*r copies. -/
theorem no_smaller (hm : m < q) (hu : 0 < u)
    (hlt : q^k * u < m^k * d) (r : Nat) :
    k*r < need m q u d r := by
  induction r with
  | zero => simp [need]
  | succ t ih =>
    apply Nat.lt_of_not_ge
    intro hf
    have ha := (need_step hm hu t _).mp hf
    have hb := fits_lower_cut (show 1+k*t ≤ need m q u d t by omega) ha
    rw [Nat.mul_succ, Nat.add_comm (k*t) k] at hb
    have hc := fits_diag_down hm (k*t) hb
    rw [Fits,tail_one] at hc
    exact Nat.not_lt_of_ge hc hlt

/-- At k*r repetitions the universal guarantee is exactly the one tail test. -/
theorem universal_power (hm : m < q) (hp : 0 < m) (hk : 2 ≤ k) (hr : 0 < r) :
    universal m q (k*r) r (m^k) (q^k) ↔
      Fits m q (m^k) (q^k) (k*r) (k*(r-1)) :=
  (uniform_threshold hm (Nat.pow_pos hp) _ _ _).trans (power_cut hm hp hk hr)

/-- No smaller number of copies can give this universal guarantee. -/
theorem copies_lower (hm : m < q) (hp : 0 < m) (hk : 2 ≤ k) {n : Nat}
    (hu : universal m q n r (m^k) (q^k)) : k*r ≤ n :=
  Nat.le_trans (need_mul_lower hm hp hk r)
    ((uniform_threshold hm (Nat.pow_pos hp) _ _ _).mp hu)

/-- The marked verifier itself rules out every strictly smaller positive budget. -/
theorem marked_no_smaller (hm : m < q) (hu : 0 < u)
    (hlt : q^k * u < m^k * d) (r : Nat) :
    ¬ JointRBR q (k*r) r u d (parallel (marked m q) (k*r)) := by
  rw [marked_iff hm hu]
  exact Nat.not_le_of_gt (no_smaller hm hu hlt r)

#print axioms universal_power
#print axioms copies_lower
#print axioms marked_no_smaller
#print axioms need_mul_lower
#print axioms power_cut
#print axioms no_smaller
end RBRThreshold

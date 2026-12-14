import General
/-!
# Exact two-round family at p = 2^(-k), k ≥ 3

This independent calculation uses only the finite product model of General.
For q = 2^k it proves the universal optimal budgets
  n = 2*k:     tail 1 q (2*k) k / q^(2*k) > 1 / q^k,
  n = 2*k+1:   1 / q^k.
All probability comparisons are integer cross-products.
-/
namespace RBRThreshold.Family
set_option autoImplicit false

variable {q k n i s h u d : Nat}

/-! ## Elementary binomial estimates, via Pascal's recurrence -/

def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, i+1 => choose n (i+1) + choose n i

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_diag (n : Nat) : 1 ≤ choose n n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [choose]
    exact Nat.le_trans ih (Nat.le_add_left _ _)

-- Every entry of row n+1 is at most half its row sum.
theorem choose_half (n i : Nat) : choose (n+1) i ≤ 2^n := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => decide
    | succ i => cases i <;> simp [choose]
  | succ n ih =>
    cases i with
    | zero => rw [choose_zero]; exact Nat.pow_pos (by decide)
    | succ i =>
      rw [choose,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add (ih _) (ih _)

-- Stepping two rows down and one column right at least doubles an entry.
theorem choose_double (n i : Nat) : 2 * choose n i ≤ choose (n+2) (i+1) := by
  have hc : choose n i ≤ choose (n+1) i := by
    cases i with
    | zero => simp [choose_zero]
    | succ i => rw [choose]; exact Nat.le_add_right _ _
  rw [choose,choose,Nat.two_mul]
  exact Nat.add_le_add (Nat.le_add_left _ _) hc

theorem choose_lower (hk : 4 ≤ k) : 2 * 2^k < choose (2*k) (k-1) := by
  induction hk with
  | refl => decide +kernel
  | @step k hk ih =>
    have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 4) hk
    rw [Nat.pow_succ,Nat.mul_succ 2 k,show k+1-1 = (k-1)+1 by
      rw [Nat.add_sub_cancel,Nat.sub_add_cancel hk1]]
    have h := Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 2)
    exact Nat.lt_of_lt_of_le (by simpa only [Nat.mul_comm,Nat.mul_assoc,
      Nat.mul_left_comm] using h) (choose_double (2*k) (k-1))

theorem tail_first (q n : Nat) : tail 1 q n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tail,tail_zero,ih]

-- Exact i survivors give a lower bound for the event "at most i".
theorem lower (q n i : Nat) :
    choose n i * (q-1)^i ≤ tail 1 q n (i+1) := by
  induction n generalizing i with
  | zero => cases i <;> simp [choose,tail]
  | succ n ih =>
    cases i with
    | zero => simp [choose_zero,tail_first]
    | succ i =>
      rw [choose,Nat.add_mul,tail,Nat.add_sub_cancel,Nat.one_mul]
      apply Nat.add_le_add (ih _)
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ (q-1)]
      exact Nat.mul_le_mul_left _ (ih _)

-- In the other direction, choose i potential survivors and allow all
-- q symbols there. Outside that set the only possible symbol is zero.
theorem upper (hq : 1 ≤ q) (hi : i ≤ n) :
    tail 1 q n (i+1) ≤ choose n i * q^i := by
  induction n generalizing i with
  | zero => simp [show i = 0 by omega,tail_first,choose_zero]
  | succ n ih =>
    by_cases he : i = n+1
    · subst i
      rw [tail_full hq (Nat.lt_succ_self _)]
      exact Nat.le_mul_of_pos_left _ (choose_diag _)
    cases i with
    | zero => simp [tail_first,choose_zero]
    | succ i =>
      rw [choose,Nat.add_mul,tail,Nat.add_sub_cancel,Nat.one_mul]
      apply Nat.add_le_add (ih (by omega))
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ q]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (ih (by omega))

-- An integer form of Bernoulli's inequality.
theorem bernoulli (q i : Nat) : (q-i) * q^i ≤ q * (q-1)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hw : (q-(i+1))*q ≤ (q-i)*(q-1) := by
      by_cases h : i+1 ≤ q
      · rw [show q-i = q-(i+1)+1 by omega,Nat.mul_sub, Nat.mul_one,
          Nat.add_mul,Nat.one_mul]
        omega
      · rw [Nat.sub_eq_zero_of_le (by omega : q ≤ i+1),Nat.zero_mul]
        exact Nat.zero_le _
    calc
      _ = ((q-(i+1))*q)*q^i := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((q-i)*(q-1))*q^i := Nat.mul_le_mul_right _ hw
      _ = ((q-i)*q^i)*(q-1) := by ac_rfl
      _ ≤ (q*(q-1)^i)*(q-1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]

theorem bernoulli_half (hq : 0 < q) (hi : 2*i ≤ q) :
    q^i ≤ 2 * (q-1)^i := by
  apply Nat.le_of_mul_le_mul_left (c := q) _ hq
  calc
    _ ≤ (2*(q-i))*q^i := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((q-i)*q^i) := Nat.mul_assoc _ _ _
    _ ≤ 2*(q*(q-1)^i) := Nat.mul_le_mul_left _ (bernoulli q i)
    _ = _ := by ac_rfl

theorem twice_le (k : Nat) : 2*k ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k = 0
    · subst k; decide
    · rw [Nat.pow_succ]; omega

theorem q_large (hk : 3 ≤ k) : 1 < 2^k :=
  Nat.lt_of_lt_of_le (by omega : 1 < 2*k) (twice_le k)

/-! ## The threshold at two adjacent copy counts -/

theorem tail_strict (hk : 3 ≤ k) : (2^k)^k < tail 1 (2^k) (2*k) k := by
  by_cases h : k = 3
  · subst k; decide +kernel
  have hk4 : 4 ≤ k := by omega
  let q := 2^k
  have hq : 1 < q := q_large hk
  have hp : 0 < (q-1)^(k-1) := Nat.pow_pos (by omega)
  have hhalf := bernoulli_half (q := q) (i := k-1) (by omega)
    (Nat.le_trans (by omega : 2*(k-1) ≤ 2*k) (twice_le k))
  have he : k-1+1 = k := by omega
  calc
    _ = q * q^(k-1) := by rw [Nat.mul_comm,← Nat.pow_succ,← Nat.add_one,he]
    _ ≤ q * (2 * (q-1)^(k-1)) := Nat.mul_le_mul_left _ hhalf
    _ = (2*q) * (q-1)^(k-1) := by ac_rfl
    _ < choose (2*k) (k-1) * (q-1)^(k-1) :=
      Nat.mul_lt_mul_of_pos_right (choose_lower hk4) hp
    _ ≤ _ := by simpa only [he] using lower q (2*k) (k-1)

-- The same upper bound has two uses: at 2k it is at most p^(k-1)
-- in probability units, at 2k+1 it is at most p^k.
theorem tail_upper (hk : 3 ≤ k) (hlo : k ≤ n) (hhi : n ≤ 2*k+1) :
    tail 1 (2^k) n k ≤ (2^k)^(k+1) := by
  let q := 2^k
  have hc : choose n (k-1) ≤ q*q := by
    have hh := choose_half (n-1) (k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
    have he : q*q = 2^(2*k) := by unfold q; rw [Nat.two_mul,Nat.pow_add]
    rw [he]
    exact Nat.le_trans hh (Nat.pow_le_pow_right (by decide) (by omega))
  have ht := upper (Nat.le_of_lt (q_large hk)) (by omega : k-1 ≤ n)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at ht
  calc
    _ ≤ choose n (k-1) * q^(k-1) := ht
    _ ≤ (q*q)*q^(k-1) := Nat.mul_le_mul_right _ hc
    _ = _ := by
      rw [show q*q = q^2 by rw [Nat.pow_two],← Nat.pow_add,
        show 2+(k-1) = k+1 by omega]

theorem next_tail_strict (hk : 3 ≤ k) :
    (2^k)^(k+1) < tail 1 (2^k) (2*k+1) (k+1) := by
  let q := 2^k
  have hq : 1 < q := q_large hk
  have hh := tail_mono (Nat.le_succ k) 1 q (2*k)
  rw [Nat.pow_succ, Nat.mul_comm,tail,Nat.add_sub_cancel]
  calc
    _ < q * tail 1 q (2*k) k :=
      Nat.mul_lt_mul_of_pos_left (tail_strict hk) (by omega)
    _ = (1 + (q-1)) * tail 1 q (2*k) k :=
      by rw [Nat.add_sub_of_le (Nat.le_of_lt hq)]
    _ ≤ _ := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) _


/-! ## Exact optimal budgets and the minimum repetition count -/

theorem one_round (hq : 1 < q) (hu : 0 < u) (s d : Nat) :
    need 1 q u d 1 ≤ s ↔ d ≤ q^s * u := by
  rw [need_step hq hu 0]
  simp [need,Fits,tail_first]

private theorem fit_from_power (hk : k ≤ s) (ht : tail 1 q s h ≤ q^(s-k))
    (hb : d ≤ q^k * u) : Fits 1 q u d s h := by
  unfold Fits
  calc
    _ ≤ q^(s-k) * (q^k * u) := Nat.mul_le_mul ht hb
    _ = _ := by rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel hk]

private theorem power_from_fit (hq : 0 < q) (hk : k ≤ s)
    (ht : q^(s-k) ≤ tail 1 q s h) (hf : Fits 1 q u d s h) : d ≤ q^k * u := by
  apply Nat.le_of_mul_le_mul_left (c := q^(s-k)) _ (Nat.pow_pos hq)
  calc
    _ ≤ tail 1 q s h * d := Nat.mul_le_mul_right _ ht
    _ ≤ q^s * u := hf
    _ = _ := by rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel hk]

-- T is strictly bigger than p^k, as a cross-product with common denominator.
theorem gap (hk : 3 ≤ k) :
    (2^k)^(2*k) < tail 1 (2^k) (2*k) k * (2^k)^k := by
  conv => lhs; rw [Nat.two_mul,Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right (tail_strict hk) (Nat.pow_pos (Nat.pow_pos (by decide)))

/-- At n=2k the sharp universal RBR error is exactly the binomial tail T. -/
theorem even_iff (hk : 3 ≤ k) (hu : 0 < u) (d : Nat) :
    universal 1 (2^k) (2*k) 2 u d ↔
      tail 1 (2^k) (2*k) k * d ≤ (2^k)^(2*k) * u := by
  let q := 2^k
  have hq : 1 < q := q_large hk
  have high : q^(2*k-k) ≤ tail 1 q (2*k) k := by
    rw [show 2*k-k = k by omega]
    exact Nat.le_of_lt (tail_strict hk)
  have low : tail 1 q (2*k) k ≤ q^(2*k-(k-1)) := by
    rw [show 2*k-(k-1) = k+1 by omega]
    exact tail_upper hk (by omega) (by omega)
  rw [uniform_threshold hq hu, need_step hq hu 1]
  constructor
  · intro hf
    by_cases hh : k ≤ need 1 q u d 1
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (tail_mono hh 1 q (2*k))) hf
    · have hb := (one_round hq hu (k-1) d).mp (by omega)
      exact fit_from_power (by omega) low hb
  · intro hf
    have hb := power_from_fit (by omega) (by omega) high hf
    have hh := (one_round hq hu k d).mpr hb
    exact Nat.le_trans (Nat.mul_le_mul_right _ (tail_mono hh 1 q (2*k))) hf

/-- At n=2k+1 the sharp universal RBR error is exactly p^k. -/
theorem odd_iff (hk : 3 ≤ k) (hu : 0 < u) (d : Nat) :
    universal 1 (2^k) (2*k+1) 2 u d ↔ d ≤ (2^k)^k * u := by
  let q := 2^k
  have hq : 1 < q := q_large hk
  have high : q^(2*k+1-k) ≤ tail 1 q (2*k+1) (k+1) := by
    rw [show 2*k+1-k = k+1 by omega]
    exact Nat.le_of_lt (next_tail_strict hk)
  have low : tail 1 q (2*k+1) k ≤ q^(2*k+1-k) := by
    rw [show 2*k+1-k = k+1 by omega]
    exact tail_upper hk (by omega) (by omega)
  rw [uniform_threshold hq hu,need_step hq hu 1]
  constructor
  · intro hf
    by_cases hh : need 1 q u d 1 ≤ k
    · exact (one_round hq hu k d).mp hh
    · have hn : k+1 ≤ need 1 q u d 1 := by omega
      have hs : Fits 1 q u d (2*k+1) (k+1) :=
        Nat.le_trans (Nat.mul_le_mul_right _ (tail_mono hn 1 q (2*k+1))) hf
      exact power_from_fit (by omega) (by omega) high hs
  · intro hb
    have hh := (one_round hq hu k d).mpr hb
    exact Nat.le_trans (Nat.mul_le_mul_right _ (tail_mono hh 1 q (2*k+1)))
      (fit_from_power (by omega) low hb)

theorem two_round_threshold (hk : 3 ≤ k) :
    need 1 (2^k) 1 ((2^k)^k) 2 = 2*k+1 := by
  have hq := q_large hk
  have hu : 0 < 1 := Nat.zero_lt_succ _
  have yes := (odd_iff hk hu ((2^k)^k)).mpr (by simp)
  have hle := (uniform_threshold hq hu _ _ _).mp yes
  have hn : ¬ universal 1 (2^k) (2*k) 2 1 ((2^k)^k) := by
    rw [even_iff hk hu, Nat.mul_one]
    exact Nat.not_le_of_gt (gap hk)
  rw [uniform_threshold hq hu] at hn
  omega

/-- All copy counts, including the lower bound for every smaller n. -/
theorem two_round_iff (hk : 3 ≤ k) (n : Nat) :
    universal 1 (2^k) n 2 1 ((2^k)^k) ↔ 2*k+1 ≤ n := by
  rw [uniform_threshold (q_large hk) (by decide),two_round_threshold hk]

#print axioms gap
#print axioms even_iff
#print axioms odd_iff
#print axioms two_round_threshold
#print axioms two_round_iff

end RBRThreshold.Family

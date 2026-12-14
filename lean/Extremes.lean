import Small
/-!
# Saturating the ordinary rejection bound forces worst-case repetition

A fixed deterministic strategy σ sends a message based on the entire
single-copy history.  With a certificate of one-round error m/q, at least
(q-m)^r out of q^r complete public-coin words lead to rejection. If σ
attains this bound, then every n-fold AND repetition of this particular
verifier has the worst-case RBR threshold. We need neither a uniqueness
assumption nor a strategy after an arbitrary change of transcript.
-/
namespace RBRThreshold.MaxOrd
set_option autoImplicit false
variable {A : Type} {q m r n u d : Nat}
variable {V D : Single A q → Bool} {σ : Single A q → A}

-- A finite sum of nonnegative differences vanishes only pointwise.
private theorem sum_pointwise (q : Nat) (f g : Fin q → Nat)
    (h : ∀ i, f i ≤ g i) (he : sumFin q f = sumFin q g) :
    ∀ i, f i = g i := by
  induction q with
  | zero => intro i; exact Fin.elim0 i
  | succ q ih =>
    rw [sumFin,sumFin] at he
    have hp := sum_mono q (fun i => f i.castSucc) (fun i => g i.castSucc)
      (fun i => h i.castSucc)
    have ht := h (Fin.last q)
    intro i
    cases i using Fin.lastCases with
    | last => omega
    | cast j =>
      exact ih (fun x => f x.castSucc) (fun x => g x.castSucc)
        (fun x => h x.castSucc) (by omega) j

-- Count all suffixes leading to rejection under this strategy.
def rejected (σ : Single A q → A) (V : Single A q → Bool) :
    Nat → Single A q → Nat
  | 0, H => if V H then 0 else 1
  | t+1, H => sumFin q (fun i => rejected σ V t ((σ H,i)::H))

def floorAt (m q t : Nat) (b : Bool) := if b then (q-m)^t else 0

def Tight (σ : Single A q → A) (V D : Single A q → Bool) (m t : Nat)
    (H : Single A q) : Prop :=
  rejected σ V t H = floorAt m q t (D H)

private theorem floor_mul (m q t : Nat) (b : Bool) :
    floorAt m q (t+1) b = (q-(if b then m else q))*(q-m)^t := by
  cases b <;> simp [floorAt, Nat.pow_succ, Nat.mul_comm]

private theorem sum_floors (m t : Nat) (f : Fin q → Bool) :
    sumFin q (fun i => floorAt m q t (f i)) = (q-exits f)*(q-m)^t := by
  unfold floorAt
  rw [split_sum, Nat.mul_zero,Nat.zero_add]

private theorem local_bound (hc : SingleCert m q r V D) (H : Single A q)
    (hl : H.length < r) (a : A) :
    exits (fun i => D ((a,i)::H)) ≤ (if D H then m else q) := by
  cases h : D H
  · exact exits_le _
  · exact hc.step _ hl h _

theorem rejection_floor (hc : SingleCert m q r V D) (σ : Single A q → A)
    (t : Nat) (H : Single A q) (hl : H.length + t = r) :
    floorAt m q t (D H) ≤ rejected σ V t H := by
  induction t generalizing H with
  | zero =>
    cases hd : D H with
    | false => exact Nat.zero_le _
    | true => simp [floorAt,rejected,hc.last H hl hd]
  | succ t ih =>
    rw [floor_mul,rejected]
    calc
      _ ≤ (q-exits (fun i => D ((σ H,i)::H)))*(q-m)^t :=
        Nat.mul_le_mul_right _
          (Nat.sub_le_sub_left (local_bound hc H (by omega) (σ H)) q)
      _ = _ := (sum_floors m t (fun i => D ((σ H,i)::H))).symm
      _ ≤ _ := sum_mono _ _ _ (fun i => ih ((σ H,i)::H)
        (by simp only [List.length_cons]; omega))

/-- The ordinary soundness bound as a count of rejections. -/
theorem ordinary_bound (hc : SingleCert m q r V D) (σ : Single A q → A) :
    (q-m)^r ≤ rejected σ V r [] := by
  simpa [floorAt,hc.root] using rejection_floor hc σ r [] (Nat.zero_add r)

-- Equality at a node forces both equality in the transition and equality
-- at every successor, including successors that are no longer doomed.
theorem tight_step (hm : m < q) (hc : SingleCert m q r V D) (t : Nat)
    (H : Single A q) (hl : H.length + (t+1) = r) (ht : Tight σ V D m (t+1) H) :
    exits (fun i => D ((σ H,i)::H)) = (if D H then m else q) ∧
    ∀ i, Tight σ V D m t ((σ H,i)::H) := by
  let f := fun i : Fin q => D ((σ H,i)::H)
  let a := fun i : Fin q => floorAt m q t (f i)
  let b := fun i : Fin q => rejected σ V t ((σ H,i)::H)
  let cap := if D H then m else q
  have bound : exits f ≤ cap := local_bound hc H (by omega) _
  have small : cap ≤ q := by unfold cap; split <;> omega
  have ab (i : Fin q) : a i ≤ b i := rejection_floor hc σ t ((σ H,i)::H)
    (by simp only [List.length_cons]; omega)
  have ha : sumFin q a = (q-exits f)*(q-m)^t := sum_floors m t f
  have hb : sumFin q b = (q-cap)*(q-m)^t := by
    unfold Tight at ht
    rw [rejected,floor_mul] at ht
    exact ht
  have both := sum_mono q a b ab
  rw [ha,hb] at both
  have hh := Nat.le_of_mul_le_mul_right both (Nat.pow_pos (by omega))
  have he : exits f = cap := by omega
  have sums : sumFin q a = sumFin q b := by rw [ha,hb,he]
  exact ⟨he,fun i => (sum_pointwise q a b ab sums i).symm⟩

def AllTight (σ : Single A q → A) (V D : Single A q → Bool) (m t : Nat) :
    (n : Nat) → Joint A q n → Prop
  | 0, _ => True
  | n+1, H => Tight σ V D m t (fstHistory H) ∧
              AllTight σ V D m t n (restHistory H)

private theorem root_tight (hc : SingleCert m q r V D)
    (ha : rejected σ V r [] = (q-m)^r) (n : Nat) : AllTight σ V D m r n [] := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    have h : Tight σ V D m r [] := by simp [Tight,ha,hc.root,floorAt]
    exact ⟨h,ih⟩

private theorem terminal_tight (n : Nat) (H : Joint A q n)
    (ha : AllTight σ V D m 0 n H) (hz : alive n (projected D n H) = 0) :
    parallel V n H = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [AllTight] at ha
    cases he : D (fstHistory H) with
    | true => simp [projected,alive,he] at hz
    | false =>
      have hv : V (fstHistory H) = true := by
        have ht := ha.1
        cases h : V (fstHistory H) with
        | true => rfl
        | false => simp [Tight,rejected,h,he,floorAt] at ht
      have hrest : alive n (projected D n (restHistory H)) = 0 := by
        simpa [projected,alive,he] using hz
      rw [parallel,hv,ih _ ha.2 hrest]
      rfl

private theorem next_tight (hm : m < q) (hc : SingleCert m q r V D) (n t : Nat)
    (H : Joint A q n) (hl : H.length + (t+1) = r) (ha : AllTight σ V D m (t+1) n H) :
    ∃ a : Vec A n, Saturated m q n (projected D n H) (updates D n H a) ∧
      ∀ c : Draw q n, AllTight σ V D m t n ((a,c)::H) := by
  induction n with
  | zero => exact ⟨(),True.intro, fun _ => True.intro⟩
  | succ n ih =>
    rw [AllTight] at ha
    obtain ⟨he,hc'⟩ := tight_step hm hc t (fstHistory H)
      (by simpa [fstHistory] using hl) ha.1
    obtain ⟨a,hs,hn⟩ := ih (restHistory H) (by simpa [restHistory] using hl) ha.2
    exact ⟨(σ (fstHistory H),a),⟨he,hs⟩, fun c => ⟨hc' c.1,hn c.2⟩⟩

theorem tight_reverse (hm : m < q) (hu : 0 < u)
    (hc : SingleCert m q r V D) {E : Joint A q n → Bool}
    (hj : JointCert q n r u d (parallel V n) E) (t : Nat) (H : Joint A q n)
    (hl : H.length + t = r) (ht : AllTight σ V D m t n H) (he : E H = true) :
    need m q u d t ≤ alive n (projected D n H) := by
  induction t generalizing H with
  | zero =>
    rw [need]
    apply Nat.le_of_not_gt
    intro hbad
    have hw := terminal_tight n H ht (by omega)
    rw [hj.last H hl he] at hw
    contradiction
  | succ t ih =>
    obtain ⟨a,hs,hn⟩ := next_tight hm hc n t H hl ht
    have low : count q n (fun c => decide (alive n (projected D n ((a,c)::H)) <
        need m q u d t)) ≤ count q n (fun c => !(E ((a,c)::H))) := by
      apply count_mono
      intro c hh
      cases hx : E ((a,c)::H) with
      | false => rfl
      | true =>
        have hcut := ih ((a,c)::H) (by simp only [List.length_cons]; omega) (hn c) hx
        exact False.elim ((Nat.not_lt_of_ge hcut) (of_decide_eq_true hh))
    rw [projected_count,product_exact _ _ _ _ _ hs] at low
    apply (need_step hm hu _ _).mpr
    apply (scaled_fits (by omega : 0 < q) (alive_le n (projected D n H))).mp
    exact Nat.le_trans (Nat.mul_le_mul_right _ low) (hj.step H (by omega) he a)

/-- An ordinary-error maximizer attaining 1-(1-m/q)^r forces the same
    quantile test as the worst protocol. The strategy is an explicit witness. -/
theorem saturated_iff (hm : m < q) (hu : 0 < u) (hc : SingleCert m q r V D)
    (ha : rejected σ V r [] = (q-m)^r) (n d : Nat) :
    JointRBR q n r u d (parallel V n) ↔ need m q u d r ≤ n := by
  constructor
  · rintro ⟨E,hj⟩
    have h := tight_reverse hm hu hc hj r [] (Nat.zero_add r) (root_tight hc ha n) hj.root
    rwa [projected_root hc.root] at h
  · intro h
    exact forward hm hu h A V ⟨D,hc⟩

/-! ## Relating the strategy witness to the finite ordinary optimum -/

open RBRThreshold.Small

private def pick (a₀ : A) (f : A → Nat) : List A → A
  | [] => a₀
  | a::xs => let z := pick a₀ f xs; if f z ≤ f a then a else z

private theorem pick_ge (a₀ : A) (f : A → Nat) (xs : List A) :
    xs.foldr (fun x z => max (f x) z) 0 ≤ f (pick a₀ f xs) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [pick,List.foldr_cons]
    split <;> omega

private theorem sum_pair (q s : Nat) (f g : Fin q → Nat)
    (hs : ∀ i, f i + g i = s) : sumFin q f + sumFin q g = q*s := by
  induction q with
  | zero => simp [sumFin]
  | succ q ih =>
    rw [sumFin,sumFin,Nat.succ_mul]
    have h := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => hs i.castSucc)
    have hh := hs (Fin.last q)
    omega

-- The arbitrary default is used only to run the fold; it is covered
-- by the message list, so the choice is always a true maximizer.
def bestStrategy (a₀ : A) (messages : List A) (V : Single A q → Bool) (r : Nat)
    (H : Single A q) : A :=
  pick a₀ (fun a => sumFin q (fun i => optimum messages V (r-(H.length+1)) ((a,i)::H))) messages

variable {messages : List A}

theorem realized (a₀ : A) (covers : ∀ a : A, a ∈ messages)
    (V : Single A q → Bool) (r t : Nat) (H : Single A q) (hl : H.length+t=r) :
    rejected (bestStrategy a₀ messages V r) V t H + optimum messages V t H = q^t := by
  induction t generalizing H with
  | zero => cases h : V H <;> simp [rejected,optimum,h]
  | succ t ih =>
    let a := bestStrategy a₀ messages V r H
    let f := fun a : A => sumFin q (fun i => optimum messages V t ((a,i)::H))
    have ht : r-(H.length+1) = t := by omega
    have he : optimum messages V (t+1) H = f a := by
      apply Nat.le_antisymm
      · have ha : a = pick a₀ f messages := by
          unfold a bestStrategy
          rw [ht]
        rw [ha,optimum]
        exact pick_ge a₀ f messages
      · have h := (optimum_score covers V r).step H (by omega) a
        simpa only [f,List.length_cons,ht, show r-H.length = t+1 by omega] using h
    rw [he,rejected,Nat.pow_succ,Nat.mul_comm]
    exact sum_pair _ _ _ (fun i => optimum messages V t ((a,i)::H))
      (fun i => ih ((a,i)::H) (by simp only [List.length_cons]; omega))

theorem ordinary_upper (a₀ : A) (covers : ∀ a : A, a ∈ messages)
    (base : SingleRBR m q r V) : optimum messages V r [] + (q-m)^r ≤ q^r := by
  obtain ⟨D,hc⟩ := base
  have h := realized a₀ covers V r r [] (Nat.zero_add r)
  have h' := ordinary_bound hc (bestStrategy a₀ messages V r)
  omega

/-- Upper endpoint with the same finite optimum as Small.optimum_iff.
    No additional strategy witness has to be supplied. -/
theorem optimum_saturated_iff (a₀ : A) (covers : ∀ a : A, a ∈ messages)
    (hm : m < q) (hu : 0 < u) (base : SingleRBR m q r V)
    (hmax : optimum messages V r [] + (q-m)^r = q^r) (n d : Nat) :
    JointRBR q n r u d (parallel V n) ↔ need m q u d r ≤ n := by
  obtain ⟨D,hc⟩ := base
  have h := realized a₀ covers V r r [] (Nat.zero_add r)
  have ha : rejected (bestStrategy a₀ messages V r) V r [] = (q-m)^r := by omega
  exact saturated_iff hm hu hc ha n d

#print axioms realized
#print axioms ordinary_upper
#print axioms optimum_saturated_iff
#print axioms ordinary_bound
#print axioms tight_step
#print axioms tight_reverse
#print axioms saturated_iff
end RBRThreshold.MaxOrd

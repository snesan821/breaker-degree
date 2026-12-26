import Breaker
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Hood
open Real Finset
open Classical
noncomputable section

lemma root_correction {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (sq : b^2 = a^2+1) :
    2*(b-a) + (1/a-1/b)/2 ≤ 1/a := by
  field_simp
  have pos := add_pos ha hb
  have eq : (b-a)*(a+b) = 1 := by nlinarith
  have all : 4*a*b*(b-a) ≤ a+b := by
    apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc (4*a*b),eq]
    nlinarith [sq_nonneg (b-a)]
  linarith

lemma root_from_three (m : ℕ) (hm : 3 ≤ m) :
    rootSum 3 + 2*(√((m:ℝ)+1)-2) + (1/2-1/√((m:ℝ)+1))/2 ≤ rootSum m := by
  induction m,hm using Nat.le_induction with
  | base =>
    have sq : √(4:ℝ) = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]
    norm_num [sq]
  | succ m _ ih =>
    have sq : √((m:ℝ)+1+1)^2 = √((m:ℝ)+1)^2+1 := by
      rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]
    have step := root_correction (by positivity) (by positivity) sq
    rw [show rootSum (m+1) = rootSum m + 1/√((m:ℝ)+1) from rfl]
    push_cast
    linarith

lemma root78 : (16.2535:ℝ) ≤ rootSum 78 := by
  have e2 : (0.707:ℝ) ≤ 1/√2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 1.4143) |>.mpr
      (by norm_num : (2:ℝ) ≤ 1.4143^2)]
  have e3 : (0.577:ℝ) ≤ 1/√3 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 1.733) |>.mpr
      (by norm_num : (3:ℝ) ≤ 1.733^2)]
  have z : (2.284:ℝ) ≤ rootSum 3 := by
    norm_num [rootSum]
    rw [one_div] at e2 e3
    linarith
  have a : (8.888:ℝ) ≤ √79 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have b : (1:ℝ)/√79 ≤ 0.113 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have l := root_from_three 78 (by decide)
  rw [show ((78:ℕ):ℝ)+1 = 79 by norm_num] at l
  linarith

lemma log79 : log 79 ≤ 4.373 := by
  have eq : (79:ℝ) ≤ 2^6*(1.0267:ℝ)^8 := by norm_num
  have lg := log_le_log (by norm_num) eq
  rw [log_mul (by norm_num) (by norm_num),log_pow,log_pow] at lg
  norm_num at lg
  linarith [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.0267)]

lemma harm_after_four (k : ℕ) (hk : 4 ≤ k) :
    harm k ≤ 25/12 + log k - 2*log 2 := by
  induction k,hk using Nat.le_induction with
  | base =>
    have eq : log 4 = 2*log 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
    norm_num [harm,eq]
  | succ k hk ih =>
    have pos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have lf := log_fraction pos
    rw [show (1:ℝ)+1/k=((k:ℝ)+1)/k by field_simp,log_div (by positivity) pos.ne'] at lf
    rw [harm,Nat.cast_add,Nat.cast_one]
    linarith

lemma harm78 : harm 78 ≤ 5.071 := by
  have e := harm_after_four 78 (by decide)
  have h := log_le_log (by positivity) (show ((78:ℕ):ℝ) ≤ 79 by norm_num)
  have a : (0.693:ℝ) < log 2 := by linarith [log_two_gt_d9]
  apply le_trans e
  calc
    _ ≤ 25/12 + (4.373:ℝ) - 2*0.693 := by gcongr; exact h.trans log79
    _ ≤ _ := by norm_num

lemma easy_budget (n : ℕ) (hn : 79 ≤ n) :
    1.388 + 3/6000 + (6+2*(11/6)^2)*log n + harm (n-1)/2 ≤
      2*(11/6)*rootSum (n-1) := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [show 79-1 = (78:ℕ) from rfl, show ((79:ℕ):ℝ) = 79 by norm_num]
    linarith only [log79,harm78,root78]
  | succ n hn ih =>
    have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have big : (64:ℝ) ≤ n := by exact_mod_cast (show 64 ≤ n by omega)
    have low : (8:ℝ) ≤ √(n:ℝ) := (le_sqrt (by norm_num) pn.le).mpr (by linarith)
    have lg := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [log_div (by positivity) pn.ne', show ((n:ℝ)+1)/n-1 = 1/n by field_simp;ring] at lg
    have up : 14/(n:ℝ) ≤ 2*(11/6)*(1/√(n:ℝ)) := by
      have rt := sqrt_pos.mpr pn
      field_simp
      nlinarith [sq_sqrt pn.le]
    have a : harm n = harm (n-1) + 1/n := by
      have q := harm.eq_2 (n-1)
      rw [show (n-1).succ=n by omega] at q
      rw [q,show ((n-1:ℕ):ℝ)+1 = n by rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one];ring]
    have b : rootSum n = rootSum (n-1) + 1/√(n:ℝ) := by
      have q := rootSum.eq_2 (n-1)
      rw [show (n-1).succ=n by omega] at q
      rw [q,show ((n-1:ℕ):ℝ)+1 = n by rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one];ring]
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,a,b]
    rw [show (14:ℝ)/n = 14*(1/n) by ring] at up
    linarith only [up,lg,ih,one_div_pos.mpr pn]

lemma sufficient79 (n : ℕ) (hn : 79 ≤ n) : Good n n (11/6) := by
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lb : (79:ℝ) ≤ n := by exact_mod_cast hn
  have plus : log ((n:ℝ)*n+1) ≤ 2*log n + 1/6000 := by
    have up := log_le_sub_one_of_pos (show 0 < ((n:ℝ)*n+1)/(n*n) by positivity)
    rw [log_div (by positivity) (by positivity),log_mul pn.ne' pn.ne'] at up
    have frac : ((n:ℝ)*n+1)/(n*n)-1 ≤ 1/6000 := by
      field_simp
      nlinarith
    linarith
  have b4 : log 4 ≤ 1.388 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  unfold Good base
  rw [log_mul (by norm_num) (by positivity),log_pow,log_mul pn.ne' pn.ne']
  rw [show ((3:ℕ):ℝ) = 3 by norm_num]
  linarith only [b4,plus,easy_budget n hn]

/-- Theorem 1, second part. Degree at most n suffices from n = 79. -/
theorem breaker_degree_n {P I : Type} [Fintype I] {n : ℕ} (hn : 79 ≤ n)
    (X : Finset P) (A : I → Finset P) (sub : ∀ i, A i ⊆ X) (size : ∀ i, n ≤ (A i).card)
    (deg : ∀ x ∈ X, (univ.filter fun i => x ∈ A i).card ≤ n) : EitherStart X A :=
  wins_at (by omega) (by omega) (r:=11/6) (by norm_num) (sufficient79 n hn) X A sub size deg

lemma harm_nn (k : ℕ) : 0 ≤ harm k := by
  induction k with
  | zero => simp [harm]
  | succ k ih => rw [harm]; positivity

lemma harm_high {n : ℕ} (h : 1 ≤ n) : harm n ≤ 1 + log n := by
  induction n,h using Nat.le_induction with
  | base => norm_num [harm]
  | succ k hk ih =>
    have pos : 0 < (k:ℝ) := by exact_mod_cast hk
    have hf := log_fraction pos
    have eq : (1:ℝ)+1/k = ((k:ℝ)+1)/k := by field_simp
    rw [eq,log_div (by positivity) pos.ne'] at hf
    rw [harm,Nat.cast_add,Nat.cast_one]
    linarith

lemma root_low (n : ℕ) : 2*√((n:ℝ)+1)-2 ≤ rootSum n := by
  induction n with
  | zero => simp [rootSum]
  | succ k ih =>
    have pos : 0 < (k:ℝ)+1 := by positivity
    have step : 2*(√((k:ℝ)+1+1)-√((k:ℝ)+1)) ≤ 1/√((k:ℝ)+1) := by
      rw [le_div_iff₀ (sqrt_pos.mpr pos)]
      nlinarith [sq_nonneg (√((k:ℝ)+1+1)-√((k:ℝ)+1)),sq_sqrt pos.le,
        sq_sqrt (show 0 ≤ (k:ℝ)+1+1 by positivity)]
    rw [rootSum,Nat.cast_add,Nat.cast_one]
    linarith

lemma slow_log {x : ℝ} (h : 0 < x) : log x ≤ 4 * √√x := by
  have eq : (√√x)^4 = x := by
    rw [show 4 = 2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt h.le]
  have a := log_pow (√√x) 4
  rw [eq] at a
  norm_num at a
  linarith [log_le_sub_one_of_pos (sqrt_pos.mpr (sqrt_pos.mpr h))]

/-- The second factor of the test. The bound is crude, with n^(1/4) replacing log n. -/
lemma second_factor {n D : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ D) :
    log (4*((D:ℝ)*n+1)^3) + harm (n-1)/2 ≤ 3*log D + 46*√√(n:ℝ) := by
  have un : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have ud : (1:ℝ) ≤ D := by exact_mod_cast hd
  have pn : (0:ℝ) < n := by linarith
  have pd : (0:ℝ) < D := by linarith
  have u := one_le_sqrt.mpr (one_le_sqrt.mpr un)
  have le : 4*((D:ℝ)*n+1)^3 ≤ 32 * (D:ℝ)^3 * n^3 := by
    have hd' : (D:ℝ)*n+1 ≤ 2*((D:ℝ)*n) := by nlinarith [one_le_mul_of_one_le_of_one_le ud un]
    calc
      _ ≤ 4 * (2*((D:ℝ)*n))^3 := by gcongr
      _ = _ := by ring
  have lg : log (4*((D:ℝ)*n+1)^3) ≤ log 32 + 3*log D + 3*log n := by
    apply (log_le_log (by positivity) le).trans_eq
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_pow,log_pow]
    norm_num
  have h1 : harm (n-1) ≤ 1 + log n := by
    apply (harm_high (show 1 ≤ n-1 by omega)).trans
    have p : (0:ℝ) < ((n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
    have := log_le_log p (show ((n-1:ℕ):ℝ) ≤ n by exact_mod_cast Nat.sub_le n 1)
    linarith
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 32 by norm_num),slow_log pn]

lemma polynomial_step {c u : ℝ} (hu : 1 ≤ u)
    (room : 58*c+192 ≤ (4-3*c^2)*u) :
    (c*u^2+4*u)*(3*(c*u^2)+46*u) ≤ (2*u^2-2)^2 := by
  have h := mul_le_mul_of_nonneg_right room (show 0 ≤ u^3 by positivity)
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg u)]

lemma growth_test {c : ℝ} {D n : ℕ} (hc : 0 ≤ c) (hn : 2 ≤ n) (hd : 1 ≤ D)
    (bound : (D:ℝ) ≤ exp (c * √(n:ℝ)))
    (room : 58*c+192 ≤ (4-3*c^2)*√√(n:ℝ)) : Test n D := by
  have un : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have pn : (0:ℝ) < n := by linarith
  have pd : (0:ℝ) < D := by exact_mod_cast hd
  have lg := log_le_log pd bound
  rw [log_exp] at lg
  have h := polynomial_step (one_le_sqrt.mpr (one_le_sqrt.mpr un)) room
  rw [sq_sqrt (sqrt_nonneg _)] at h
  have low := root_low (n-1)
  rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one,sub_add_cancel] at low
  have first : log ((D:ℝ)*n) ≤ c*√(n:ℝ) + 4*√√(n:ℝ) := by
    rw [log_mul pd.ne' pn.ne']
    linarith [slow_log pn]
  have nn : 0 ≤ log (4*((D:ℝ)*n+1)^3) + harm (n-1)/2 := by
    have a : 0 ≤ log (4*((D:ℝ)*n+1)^3) := log_nonneg (by
      have b : (1:ℝ) ≤ ((D:ℝ)*n+1)^3 := one_le_pow₀ (by linarith [mul_pos pd pn])
      linarith)
    linarith [harm_nn (n-1)]
  unfold Test
  calc
    _ ≤ (c*√(n:ℝ)+4*√√(n:ℝ))*(3*(c*√(n:ℝ))+46*√√(n:ℝ)) :=
      mul_le_mul first (by linarith [second_factor hn hd]) nn (by positivity)
    _ ≤ _ := h.trans (pow_le_pow_left₀ (by linarith [one_le_sqrt.mpr un]) low 2)

/-- Theorem 1, first part. The cutoff depends only on c. The degree, board and family come later. -/
theorem breaker_exp_sqrt (c : ℝ) (hc : c < 2/√3) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ D : ℕ, (D:ℝ) ≤ exp (c * √n) →
    ∀ {P I : Type} [Fintype I] (X : Finset P) (A : I → Finset P),
    (∀ i, A i ⊆ X) → (∀ i, n ≤ (A i).card) →
    (∀ x ∈ X, (univ.filter fun i => x ∈ A i).card ≤ D) → EitherStart X A := by
  let a := max c 0
  have ap : 0 ≤ a := le_max_right _ _
  have ah : a < 2/√3 := max_lt hc (by positivity)
  have hg : 0 < 4-3*a^2 := by
    have h := (lt_div_iff₀ (by positivity : (0:ℝ) < √3)).mp ah
    have sq := pow_lt_pow_left₀ h (by positivity) (show (2:ℕ) ≠ 0 by decide)
    rw [mul_pow,sq_sqrt (by norm_num)] at sq
    linarith
  let u := (58*a+192)/(4-3*a^2)
  have hu : 0 ≤ u := by unfold u; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((u^2)^2)
  refine ⟨N+2,?_⟩
  intro n nn D hD P I inst X A sub size deg
  have hn : 2 ≤ n := by omega
  have un : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have le : u ≤ √√(n:ℝ) :=
    (Real.le_sqrt hu (sqrt_nonneg _)).mpr
      ((Real.le_sqrt (sq_nonneg u) (by positivity)).mpr (hN.le.trans un))
  have room := (div_le_iff₀ hg).mp le
  rw [mul_comm _ (4-3*a^2)] at room
  have hd : 1 ≤ max D 1 := le_max_right _ _
  have bound : ((max D 1 : ℕ):ℝ) ≤ exp (a * √n) := by
    rw [Nat.cast_max,Nat.cast_one]
    refine max_le (hD.trans (exp_le_exp.mpr ?_)) (one_le_exp (by positivity))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  exact wins hn hd (growth_test ap hn hd bound room) X A sub size
    (fun x hx => (deg x hx).trans (le_max_left _ _))
end
end Hood
#print axioms Hood.breaker_degree_n
#print axioms Hood.breaker_exp_sqrt

import Breaker
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Hood
open Finset Real Classical Filter Topology
noncomputable section
variable {P I : Type} [Fintype I]

lemma midpoint {z : ℝ} (hz : 0 < z) : 1/(z+1/2) ≤ log (1+1/z) := by
  let x := 1/(2*z+1)
  have h : x < 1 := (div_lt_iff₀ (by positivity : 0 < 2*z+1)).mpr (by linarith)
  have u := sum_range_le_log_div (by unfold x; positivity) h 1
  have eq : (1+x)/(1-x) = 1+1/z := by
    rw [div_eq_iff (by linarith : 1-x ≠ 0)]
    unfold x
    field_simp
    ring
  rw [eq] at u
  norm_num at u
  rw [show 1/(z+1/2) = 2*x by unfold x; field_simp]
  rw [one_div z]
  linarith

/-- Rational bounds suffice for the two logarithms in the endpoint proof. -/
private lemma taylor {x : ℝ} (h : 0 ≤ x) :
    (∑ i ∈ range 6, (x/16)^i / (Nat.factorial i : ℝ))^16 ≤ exp x := by
  have a := pow_le_pow_left₀ (by positivity)
    (sum_le_exp_of_nonneg (show 0 ≤ x/16 by positivity) 6) 16
  rw [← exp_nat_mul,show (16:ℕ)*(x/16) = x by push_cast; ring] at a
  exact a

lemma log₁ : log 101762 < 11.533 := by
  apply (log_lt_iff_lt_exp (by norm_num)).mpr
  apply lt_of_lt_of_le _ (taylor (by norm_num))
  norm_num [sum_range_succ,Nat.factorial]

lemma log₂ : log 2337 < 7.758 := by
  apply (log_lt_iff_lt_exp (by norm_num)).mpr
  apply lt_of_lt_of_le _ (taylor (by norm_num))
  norm_num [sum_range_succ,Nat.factorial]

private lemma cost_linear {n : ℝ} (hn : 319 ≤ n) :
    initialCost n n ≤ 35.6 + 6*log (n/319) := by
  let t := n/319
  have ht : 1 ≤ t := by unfold t; linarith
  have tp : 0 < t := zero_lt_one.trans_le ht
  have eq : n = 319*t := by unfold t; ring
  have le : n*n+1 ≤ 101762*t^2 := by rw [eq]; nlinarith
  have l := log_le_log (by nlinarith) le
  rw [log_mul (by norm_num) (by positivity),log_pow] at l
  unfold initialCost
  rw [log_pow]
  change 1 + _ ≤ 35.6+6*log t
  push_cast at *
  linarith [log₁]

private lemma label_linear {n L : ℝ} (hn : 319 ≤ n) (hp : 0 < L)
    (hl : L ≤ 35.6 + 6*log (n/319)) :
    log (1+(n+0.001)/5*(L+1)) ≤ 7.758 + 2*log (n/319) := by
  let t := n/319
  have ht : 1 ≤ t := by unfold t; linarith
  have tp : 0 < t := zero_lt_one.trans_le ht
  have np : 0 < n := by linarith
  have hu := log_nonneg ht
  have scale : (n+0.001)/5 ≤ (319.001/5)*t := by unfold t; linarith
  have major : 1+(n+0.001)/5*(L+1) ≤ 2337*t*(1+log t) := by
    have m : L+1 ≤ 36.6+6*log t := by change L ≤ 35.6 + 6*log t at hl; linarith
    nlinarith only [ht,mul_nonneg tp.le hu,mul_le_mul scale m (by linarith) (by positivity)]
  refine (log_le_log (by positivity) major).trans ?_
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) tp.ne']
  change _ ≤ 7.758 + 2*log t
  linarith [log₂,log_le_sub_one_of_pos (show 0 < 1+log t by positivity)]

lemma linear_test {n : ℝ} (hn : 319 ≤ n) :
    Criterion n n (1000*n^2) (5000*n) (initialCost n n) := by
  let L := initialCost n n
  let z := (1+1/(1000*n))*L+5
  let u := log (n/319)
  have np : 0 < n := by linarith
  have hu : 0 ≤ u := log_nonneg (by linarith)
  have l : 0 < L := by
    unfold L initialCost
    have hi : 1 ≤ (n*n+1)^3 := one_le_pow₀ (by nlinarith)
    linarith [log_nonneg hi]
  have zp : 0 < z := by unfold z; positivity
  have hl : L ≤ 35.6+6*u := cost_linear hn
  have a : z+1/2 ≤ 41.11+7*u := by
    have tiny : 1/(1000*n) ≤ 1/319000 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    unfold z
    nlinarith [mul_le_mul_of_nonneg_right tiny l.le]
  have b := label_linear hn l hl
  have prod : (41.11+7*u)*(7.758+2*u) < n := by
    have m := quadratic_le_exp_of_nonneg hu
    rw [show exp u = n/319 from exp_log (by positivity)] at m
    nlinarith
  have k : 1000*n^2/budget n (1000*n^2) (5000*n) L = 1/z := by
    have pos : 0 < budget n (1000*n^2) (5000*n) L := by unfold budget; positivity
    rw [div_eq_div_iff pos.ne' zp.ne']
    unfold budget z
    field_simp
    ring
  unfold Criterion
  change log (1+(1000*n^2+n)/(5000*n) * min n (L+1)) < n * log (1+1000*n^2/budget n _ _ L)
  rw [k,show (1000*n^2+n)/(5000*n) = (n+0.001)/5 by field_simp; ring]
  refine lt_of_le_of_lt (log_le_log (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_right n (L+1))
      (show 0 ≤ (n+0.001)/5 by positivity)) _)) ?_
  refine lt_of_le_of_lt b (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (midpoint zp) np.le))
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity),mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right a (by positivity)) prod

/-- Problem 2.14 for every n from 319 onwards. -/
theorem breaker_degree_n (n : ℕ) (hn : 319 ≤ n)
    (X : Finset P) (A : I → Finset P) (sub : ∀ i, A i ⊆ X) (size : ∀ i, n ≤ (A i).card)
    (deg : ∀ x ∈ X, (univ.filter fun i => x ∈ A i).card ≤ n) : EitherStart X A := by
  have np : 0 < n := by omega
  apply wins np (s:=5000*n) (K:=1000*n^2) (by positivity) (by positivity)
    le_rfl _ X A sub size deg
  push_cast
  exact linear_test (by exact_mod_cast hn)

/-- Divide each logarithm by x = √n. This upper bound is independent of D. -/
private def major (c x : ℝ) := c + log 4 / x + 2 * (log x / x)

private lemma eventually_small {c : ℝ} (hc : 3*c^2 < 1) :
    ∀ᶠ x : ℝ in atTop, ((1+1/x^2)*(3*major c x) + (3/2)/x) * major c x < 1 := by
  have h : Tendsto (major c) atTop (𝓝 c) := by
    have hlog : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hc' : Tendsto (fun _ : ℝ => c) atTop (𝓝 c) := tendsto_const_nhds
    unfold major
    simpa using
      ((hc'.add ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_div_atTop (log 4))).add (hlog.const_mul 2))
  have h2 : Tendsto (fun x : ℝ => 1+1/x^2) atTop (𝓝 1) := by
    simpa using (((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_div_atTop
      (1:ℝ)).const_add 1)
  have h3 := ((h2.mul (h.const_mul 3)).add ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_div_atTop (3/2:ℝ))).mul h
  exact h3.eventually (gt_mem_nhds (by nlinarith))

private lemma compare_logs {c x D : ℝ} (hx : 1 ≤ x) (hd : 1 ≤ D)
    (bound : D ≤ exp (c*x)) :
    log (1+D*x^2+D) ≤ major c x * x ∧ lambda (x^2) D ≤ 3*(major c x * x) := by
  have xp : 0 < x := by linarith
  have dp : 0 < D := by linarith
  have one : 1 ≤ x^2 := by nlinarith
  have big : D ≤ D*x^2 := by nlinarith
  have more := mul_le_mul_of_nonneg_right bound (sq_nonneg x)
  have val : log (4 * exp (c*x) * x^2) = major c x * x := by
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
        log_exp,log_pow]
    unfold major
    push_cast
    field_simp
    ring
  rw [← val]
  constructor
  · apply log_le_log (by positivity)
    linarith
  · unfold lambda
    rw [show 3*log (4 * exp (c*x) * x^2) = log ((4 * exp (c*x) * x^2)^3)
        by rw [log_pow]; norm_num]
    apply log_le_log (by positivity)
    calc
      _ ≤ (2*(D*x^2+1))^3 := by
        rw [mul_pow]
        gcongr
        norm_num
      _ ≤ _ := by apply pow_le_pow_left₀ (by positivity); linarith

private lemma asymptotic_test {c x D : ℝ} (hx : 1 ≤ x) (hd : 1 ≤ D)
    (bound : D ≤ exp (c*x))
    (small : ((1+1/x^2)*(3*major c x) + (3/2)/x) * major c x < 1) :
    log (1+D*x^2+D) < x^2 * log (1+D*x^2/((D*x^2+D)*lambda (x^2) D+D*x^2)) := by
  have xp : 0 < x := by linarith
  have dp : 0 < D := by linarith
  obtain ⟨lb,la⟩ := compare_logs hx hd bound
  let z := (1+1/x^2)*lambda (x^2) D + 1
  have ll : 0 ≤ lambda (x^2) D := by
    apply log_nonneg
    have one : 1 ≤ (D*x^2+1)^3 := one_le_pow₀ (by nlinarith [mul_nonneg dp.le (sq_nonneg x)])
    linarith
  have zp : 0 < z := by unfold z; positivity
  have zz : D*x^2/((D*x^2+D)*lambda (x^2) D+D*x^2) = 1/z := by
    rw [div_eq_div_iff (by positivity) zp.ne']
    unfold z
    field_simp
  rw [zz]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (midpoint zp) (sq_nonneg _))
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity)]
  have up : z+1/2 ≤ ((1+1/x^2)*(3*major c x)+(3/2)/x)*x := by
    unfold z
    have h := mul_le_mul_of_nonneg_left la (show 0 ≤ 1+1/x^2 by positivity)
    rw [add_mul (a:=(1+1/x^2)*(3*major c x)),div_mul_cancel₀ _ xp.ne']
    linarith
  have lp : 0 ≤ log (1+D*x^2+D) := log_nonneg (by nlinarith [mul_nonneg dp.le (sq_nonneg x)])
  have mm := lp.trans lb
  refine lt_of_le_of_lt (mul_le_mul lb up (by positivity) mm) ?_
  nlinarith only [mul_lt_mul_of_pos_right small (sq_pos_of_pos xp)]

/-- Theorem 1. The cutoff depends only on c, before any board or index type is chosen. -/
theorem breaker_exp_sqrt (c : ℝ) (hc : c < 1/√3) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ D : ℕ, (D:ℝ) ≤ exp (c * √n) →
    ∀ {P I : Type} [Fintype I] (X : Finset P) (A : I → Finset P),
    (∀ i, A i ⊆ X) → (∀ i, n ≤ (A i).card) →
    (∀ x ∈ X, (univ.filter fun i => x ∈ A i).card ≤ D) → EitherStart X A := by
  let a := max c 0
  have ap : 0 ≤ a := le_max_right _ _
  have ah : a < 1/√3 := max_lt hc (by positivity)
  have ha : 3*a^2 < 1 := by
    have e := (lt_div_iff₀ (by positivity : 0 < √3)).mp ah
    have m : (a*√3)^2 < 1^2 := by gcongr
    rwa [mul_pow,sq_sqrt (by norm_num),one_pow,mul_comm] at m
  have tend : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tend.eventually (eventually_small ha))
  refine ⟨max 1 N,?_⟩
  intro n hn D hD P I inst X A sub size deg
  have np : 0 < n := (le_max_left 1 N).trans hn
  have xp : (1:ℝ) ≤ √(n:ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
    exact_mod_cast np
  let d := max D 1
  have hd : 1 ≤ d := le_max_right _ _
  have bound : (d:ℝ) ≤ exp (a * √n) := by
    unfold d
    rw [Nat.cast_max,Nat.cast_one]
    refine max_le (hD.trans (exp_le_exp.mpr ?_)) (one_le_exp (by positivity))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have test := asymptotic_test xp (by exact_mod_cast hd) bound (hN n ((le_max_right 1 N).trans hn))
  rw [sq_sqrt (by positivity)] at test
  apply finite_bound np (K:=d*n) (D:=d) (by positivity) _ X A sub size
    (fun x hx => (deg x hx).trans (le_max_left _ _))
  push_cast
  exact test

end
end Hood
#print axioms Hood.breaker_degree_n
#print axioms Hood.breaker_exp_sqrt

import Bounds

/-! Sharpness of the linear cutoff for equation (1) only. -/
namespace Hood
noncomputable section
open Real Finset Set

private lemma exp_upper (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    exp (m-y) ≤ 2.718282^m / (∑ i ∈ Finset.range 6, y^i / (Nat.factorial i : ℝ)) := by
  rw [exp_sub,← mul_one (m:ℝ),exp_nat_mul]
  have pos : 0 < (∑ i ∈ Finset.range 6, y^i / (Nat.factorial i : ℝ)) :=
    Finset.sum_pos' (fun _ _ => by positivity) ⟨0,by simp,by norm_num⟩
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (exp_pos _).le
    (exp_one_lt_d9.le.trans (by norm_num)) m) pos (sum_le_exp_of_nonneg hy 6)

private lemma cost318 : 35.57 ≤ initialCost 318 318 := by
  unfold initialCost
  rw [← sub_le_iff_le_add',le_log_iff_exp_le (by norm_num)]
  rw [show (35.57:ℝ)-1 = (35:ℕ)-0.43 by norm_num]
  apply le_trans (exp_upper 35 (by norm_num))
  norm_num [sum_range_succ,Nat.factorial]

private lemma peak : exp 7.669 ≤ 2141 := by
  rw [show (7.669:ℝ) = (8:ℕ)-0.331 by norm_num]
  apply le_trans (exp_upper 8 (by norm_num))
  norm_num [sum_range_succ,Nat.factorial]

private def curve (t : ℝ) := (318/t - 36.06)*exp t
private def velocity (t : ℝ) := (318*t - 36.06*t^2 - 318)/t^2 * exp t

private lemma curve_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt curve (velocity t) t := by
  have d := (((hasDerivAt_const t (318:ℝ)).div (hasDerivAt_id' t) ht.ne').sub_const 36.06).mul (hasDerivAt_exp t)
  convert! d using 1
  unfold velocity
  simp only [Pi.div_apply]
  field_simp
  ring

private lemma near_peak {t : ℝ} (lo : 7.668 ≤ t) (hi : t ≤ 7.669) : curve t ≤ 11629 := by
  have val : 318/t - 36.06 ≤ 318/7.668 - 36.06 := by gcongr
  exact (mul_le_mul val ((exp_le_exp.mpr hi).trans peak) (exp_pos _).le (by norm_num)).trans
    (by norm_num)

private lemma curve_bound {t : ℝ} (ht : 2 ≤ t) : curve t ≤ 11629 := by
  have pos : ∀ x ∈ Icc (2:ℝ) 7.668, 0 < x := fun x h => by linarith [h.1]
  have pos' : ∀ x ∈ Ici (7.669:ℝ), 0 < x := fun x h => by linarith [mem_Ici.mp h]
  by_cases h : t ≤ 7.668
  · have mono : MonotoneOn curve (Icc 2 7.668) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=velocity) (convex_Icc _ _)
        (fun x hx => (curve_deriv (pos x hx)).continuousAt.continuousWithinAt)
        (fun x hx => (curve_deriv (pos x (interior_subset hx))).hasDerivWithinAt)
      intro x hx
      obtain ⟨l,r⟩ := mem_Icc.mp (interior_subset hx)
      unfold velocity
      have hprod := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)
      exact mul_nonneg (div_nonneg (by nlinarith) (sq_nonneg _)) (exp_pos _).le
    exact (mono ⟨ht,h⟩ ⟨by norm_num,le_rfl⟩ h).trans (near_peak le_rfl (by norm_num))
  by_cases k : t ≤ 7.669
  · exact near_peak (le_of_not_ge h) k
  have anti : AntitoneOn curve (Ici 7.669) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=velocity) (convex_Ici _)
      (fun x hx => (curve_deriv (pos' x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (curve_deriv (pos' x (interior_subset hx))).hasDerivWithinAt)
    intro x hx
    have u := mem_Ici.mp (interior_subset hx)
    unfold velocity
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x-7.669)]) (sq_nonneg _))
      (exp_pos _).le
  have l := le_of_not_ge k
  exact (anti (mem_Ici.mpr le_rfl) l l).trans (near_peak (by norm_num) le_rfl)


private lemma exp_bound318 {r : ℝ} (hr : 0 < r) :
    318/(36.06+r) ≤ log (1+11629/r) := by
  let t := 318/(36.06+r)
  have pt : 0 < t := by unfold t; positivity
  have prod : t * (36.06+r) = 318 := div_mul_cancel₀ _ (by positivity)
  have rt : 318/t - 36.06 = r := by
    rw [sub_eq_iff_eq_add, div_eq_iff pt.ne']; linarith
  apply (le_log_iff_exp_le (by positivity)).mpr
  change exp t ≤ _
  rw [← sub_le_iff_le_add',le_div_iff₀ hr]
  by_cases big : 2 ≤ t
  · have f := curve_bound big
    rw [curve,rt] at f
    nlinarith
  have e : exp t ≤ 9 := by
    have m : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    apply le_trans (exp_le_exp.mpr (le_of_not_ge big))
    rw [m]; nlinarith [exp_one_lt_three,exp_pos 1]
  have low := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
  rw [exp_neg,inv_mul_cancel₀ (exp_pos t).ne'] at low
  have up : exp t - 1 ≤ 9*t := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right up hr.le]

private lemma trapezoid {z : ℝ} (hz : 35 ≤ z) : log (1+1/z) ≤ 1/(z+0.49) := by
  have p : 0 < z := by linarith
  let x := 1/(2*z+1)
  have h : x < 1 := (div_lt_iff₀ (by positivity : 0 < 2*z+1)).mpr (by linarith)
  have u := log_div_le_sum_range_add (by unfold x; positivity) h 0
  have eq : (1+x)/(1-x) = 1+1/z := by
    rw [div_eq_iff (by linarith : 1-x ≠ 0)]
    unfold x
    field_simp
    ring
  rw [eq] at u
  simp only [sum_range_zero,zero_add,mul_zero,pow_one] at u
  have dx : 0 < 1-x^2 := by nlinarith [show 0 < x by unfold x; positivity]
  have tr : 2*(x/(1-x^2)) = (2*z+1)/(2*z*(z+1)) := by
    rw [← mul_div_assoc,div_eq_div_iff dx.ne' (by positivity)]
    unfold x
    field_simp
    ring
  have tv : (2*z+1)/(2*z*(z+1)) ≤ 1/(z+0.49) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith

/-- No choice of the parameters in (1) covers n = D = 318.
    This is a statement about the test, not an assertion that Maker wins. -/
theorem criterion_fails_318 {s K L : ℝ} (hs : 0 < s) (hk : 0 < K)
    (hl : initialCost 318 318 ≤ L) : ¬ Criterion 318 318 K s L := by
  let r := 318*s/(K+318)
  let z := budget 318 K s L / K
  have rp : 0 < r := by unfold r; positivity
  have lb := cost318.trans hl
  have lp : 0 < L := by linarith
  have rz : 35.57+r ≤ z := by
    have eq : z = (K+318)/K * (L+r) := by unfold z r budget; field_simp
    rw [eq]
    have : 1 ≤ (K+318)/K := by rw [le_div_iff₀ hk]; linarith
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ L+r)]
  have changevar : K/budget 318 K s L = 1/z := by unfold z; rw [one_div,inv_div]
  unfold Criterion
  rw [changevar,not_lt]
  calc
    _ ≤ 318 * (1/(z+0.49)) := by gcongr; exact trapezoid (by linarith)
    _ ≤ 318/(36.06+r) := by rw [← mul_div_assoc,mul_one]; apply div_le_div_of_nonneg_left (by norm_num) (by positivity); linarith
    _ ≤ _ := exp_bound318 rp
    _ ≤ _ := by
      apply log_le_log (by positivity)
      have small : 36.57 ≤ min 318 (L+1) := le_min (by norm_num) (by linarith)
      have eq : 11629/r = (K+318)/s * (11629/318) := by unfold r; field_simp
      rw [eq]
      gcongr
      exact le_trans (by norm_num) small

end
end Hood
#print axioms Hood.criterion_fails_318

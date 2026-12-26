import Bounds

/-! The test, not the game: test (A) fails at D = n = 78. -/
namespace Hood
open Real
noncomputable section

private lemma mid_step {k : ℝ} (hk : 1 ≤ k) :
    1/√k ≤ 2*(√(k+1/2) - √(k-1/2)) := by
  have a := sqrt_pos.mpr (show 0 < k by linarith)
  have b := sqrt_pos.mpr (show 0 < k+1/2 by linarith)
  have c := sqrt_pos.mpr (show 0 < k-1/2 by linarith)
  have sa := sq_sqrt (show 0 ≤ k by linarith)
  have sb := sq_sqrt (show 0 ≤ k+1/2 by linarith)
  have sc := sq_sqrt (show 0 ≤ k-1/2 by linarith)
  have sum : √(k+1/2) + √(k-1/2) ≤ 2*√k := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (√(k+1/2) - √(k-1/2))]
  have one : (√(k+1/2) - √(k-1/2)) * (√(k+1/2) + √(k-1/2)) = 1 := by nlinarith
  have pos : 0 ≤ √(k+1/2) - √(k-1/2) := sub_nonneg.mpr (sqrt_le_sqrt (by linarith))
  rw [div_le_iff₀ a]
  nlinarith [mul_le_mul_of_nonneg_left sum pos]

private lemma root_high (m : ℕ) (hm : 3 ≤ m) :
    rootSum m ≤ rootSum 3 + 2*(√((m:ℝ)+1/2) - √(3.5:ℝ)) := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    have s := mid_step (show (1:ℝ) ≤ (m:ℝ)+1 by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
    rw [show (m:ℝ)+1-1/2 = m+1/2 by ring] at s
    rw [show rootSum (m+1) = rootSum m + 1/√((m:ℝ)+1) from rfl]
    push_cast
    linarith

private lemma root77 : rootSum 77 ≤ 16.151 := by
  have e2 : 1/√2 ≤ (0.70711:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(le_sqrt (by norm_num) (by norm_num)).mpr (show (1.41421:ℝ)^2 ≤ 2 by norm_num)]
  have e3 : 1/√3 ≤ (0.57736:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(le_sqrt (by norm_num) (by norm_num)).mpr (show (1.73205:ℝ)^2 ≤ 3 by norm_num)]
  have z : rootSum 3 ≤ (2.28447:ℝ) := by
    norm_num [rootSum]
    rw [one_div] at e2 e3
    linarith
  have h := root_high 77 (by decide)
  have b : √(((77:ℕ):ℝ)+1/2) ≤ 8.80341 := sqrt_le_iff.mpr (by norm_num)
  have c : (1.87082:ℝ) ≤ √(3.5:ℝ) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

private lemma log78 : (4.3564:ℝ) ≤ log 78 := by
  have s := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 0.025 by norm_num)
  have e : (2:ℝ)^6*(1+0.025)^8 ≤ 78 := by norm_num
  have l := log_le_log (by norm_num) e
  rw [log_mul (by norm_num) (by norm_num),log_pow,log_pow] at l
  norm_num at l s
  linarith [log_two_gt_d9]

private lemma harm_low (k : ℕ) (hk : 10 ≤ k) :
    harm 10 + log ((k:ℝ)+1) - log 11 ≤ harm k := by
  induction k,hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have p : (0:ℝ) < (k:ℝ)+1 := by positivity
    have l := log_le_sub_one_of_pos (show 0 < ((k:ℝ)+1+1)/(k+1) by positivity)
    rw [log_div (by positivity) p.ne',show ((k:ℝ)+1+1)/(k+1)-1 = 1/(k+1) by field_simp; ring] at l
    rw [show harm (k+1) = harm k + 1/((k:ℝ)+1) from rfl]
    push_cast
    linarith

private lemma harm77 : (4.87:ℝ) ≤ harm 77 := by
  have h := harm_low 77 (by decide)
  have t : (2.92:ℝ) ≤ harm 10 := by norm_num [harm]
  have l : log 11 ≤ 2.4051 := by
    have e : (11:ℝ) ≤ 2^3*(1.0407)^8 := by norm_num
    have l := log_le_log (by norm_num) e
    rw [log_mul (by norm_num) (by norm_num),log_pow,log_pow] at l
    norm_num at l
    linarith [log_two_lt_d9,log_le_sub_one_of_pos (show (0:ℝ) < 1.0407 by norm_num)]
  rw [show ((77:ℕ):ℝ)+1 = 78 by norm_num] at h
  linarith [log78]

/-- At D = n = 78 the finite test fails. This says nothing about who wins the game there. -/
theorem test_fails_78 : ¬ Test 78 78 := by
  unfold Test
  rw [not_le,show (78-1:ℕ) = 77 from rfl]
  have l : log (((78:ℕ):ℝ)*(78:ℕ)) = 2*log 78 := by
    push_cast; rw [log_mul (by norm_num) (by norm_num)]; ring
  have b : 1.386 + 6*log 78 ≤ log (4*(((78:ℕ):ℝ)*(78:ℕ)+1)^3) := by
    have h := log_le_log (by norm_num) (show (2:ℝ)^2*78^6 ≤ 4*(((78:ℕ):ℝ)*(78:ℕ)+1)^3 by norm_num)
    rw [log_mul (by norm_num) (by norm_num),log_pow,log_pow] at h
    norm_num at h ⊢
    linarith [log_two_gt_d9]
  rw [l]
  have t := pow_le_pow_left₀ (rootSum_nn 77) root77 2
  have m := mul_le_mul (show (8.7128:ℝ) ≤ 2*log 78 by linarith [log78])
    (show (29.959:ℝ) ≤ log (4*(((78:ℕ):ℝ)*(78:ℕ)+1)^3) + harm 77/2 by linarith [log78,harm77])
    (by norm_num) (by linarith [log78])
  norm_num at t m ⊢
  linarith

/-- Hence no r works in the inequality of `wins_at` either. -/
theorem criterion_fails_78 (r : ℝ) : ¬ Good 78 78 r :=
  fun g => test_fails_78 (g.test (by norm_num) (by norm_num))
end
end Hood
#print axioms Hood.criterion_fails_78

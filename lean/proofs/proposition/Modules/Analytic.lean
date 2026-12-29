import Mathlib
namespace DomTrace
open Real
theorem tangent (x : ℝ) (hx : 0 < x) :
    log x ≤ x-1 ∧ log x ≤ 2*x-1-log 2 ∧ log x ≤ 4*x-1-2*log 2 ∧
    log x ≤ x/2-1+log 2 := by
  have a := log_le_sub_one_of_pos (show 0 < 2*x by positivity)
  have b := log_le_sub_one_of_pos (show 0 < 2*(2*x) by positivity)
  have c := log_le_sub_one_of_pos (show 0 < x/2 by positivity)
  rw [log_mul (by norm_num) hx.ne'] at a
  rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) hx.ne'] at b
  rw [log_div hx.ne' (by norm_num)] at c
  exact ⟨log_le_sub_one_of_pos hx, by linarith, by linarith, by linarith⟩

theorem scalar (x : ℝ) (p : 0 < x) (a : x ≠ 1) (b : x ≠ 2)
    (d : x^2-3*x+1 ≠ 0) :
    6*log x + 9*log (x-1) + 6*log (x-2) + 4*log (x^2-3*x+1) <
      4*(x^2-x-2) := by
  obtain ⟨_,x1,x2,x3⟩ := tangent x p
  obtain ⟨a0,a1,_,a3⟩ := tangent _ (abs_pos.mpr (sub_ne_zero.mpr a))
  obtain ⟨b0,b1,_,b3⟩ := tangent _ (abs_pos.mpr (sub_ne_zero.mpr b))
  obtain ⟨d0,d1,_,d3⟩ := tangent _ (abs_pos.mpr d)
  rw [← log_abs (x-1),← log_abs (x-2),← log_abs (x^2-3*x+1)]
  have lo := log_two_gt_d9
  have hi := log_two_lt_d9
  rcases lt_or_gt_of_ne a with h|h
  · simp only [abs_of_neg (show x-1 < 0 by linarith),abs_of_neg (show x-2 < 0 by linarith)] at *
    rcases lt_or_gt_of_ne d with q|q
    · rw [abs_of_neg q] at *
      linarith only [x1,a1,b0,d1,lo,hi,sq_nonneg (3*x-2)]
    · rw [abs_of_pos q] at *
      nlinarith only [x2,a0,b3,d1,lo,hi,mul_pos p (sub_pos.mpr h),p]
  rw [abs_of_pos (show 0 < x-1 by linarith)] at *
  rcases lt_or_gt_of_ne b with k|k
  · have q : x^2-3*x+1 < 0 := by nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr k)]
    simp only [abs_of_neg (show x-2 < 0 by linarith),abs_of_neg q] at *
    linarith only [x3,a1,b1,d0,lo,hi,sq_nonneg (16*x-25)]
  rw [abs_of_pos (show 0 < x-2 by linarith)] at *
  rcases lt_or_gt_of_ne d with q|q
  · rw [abs_of_neg q] at *
    linarith only [x3,a0,b1,d1,lo,hi,sq_nonneg (6*x-13)]
  · rw [abs_of_pos q] at *
    linarith only [x3,a3,b0,d3,lo,hi,sq_nonneg (8*x-23)]
end DomTrace

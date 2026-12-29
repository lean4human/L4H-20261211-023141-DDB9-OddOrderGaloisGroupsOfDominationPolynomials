import Foundation
import Analytic
open Polynomial
namespace DomTrace
variable {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K]

omit [IsGalois ℚ K] in
theorem quadFix (odd : Odd (Nat.card (K ≃ₐ[ℚ] K))) (y : K) (hy : y^2-3*y+1 = 0)
    (s : (K ≃ₐ[ℚ] K)) : s y = y := by
  have h : (s y)^2-3*s y+1 = 0 := by simpa [map_ofNat] using congrArg s hy
  have eq : s y = y ∨ s y = 3-y := by
    apply or_iff_not_imp_left.mpr
    intro ne
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (s y-y)*(s y-(3-y)) = 0 by linear_combination h-hy)).resolve_left
    exact sub_ne_zero.mpr ne
  rcases eq with e|e
  · exact e
  have z : (s^2) y = y := by
    change s (s y) = _
    rw [e,map_sub,map_ofNat,e]
    ring
  obtain ⟨k,hk⟩ := odd
  have q : ∀ t : ℕ, ((s^2)^t) y = y := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ]
      change ((s^2)^t) ((s^2) y) = _
      rw [z,ih]
  have pow : s ^ Fintype.card (K ≃ₐ[ℚ] K) = 1 := pow_card_eq_one
  rw [← Nat.card_eq_fintype_card,hk,pow_succ',pow_mul] at pow
  have a := DFunLike.congr_fun pow y
  change s (((s^2)^k) y) = y at a
  rwa [q] at a

theorem normLog (E : K →+* ℝ) (y : K) (hy : IsIntegral ℤ y) (ne : y ≠ 0) :
    0 ≤ ∑ s : (K ≃ₐ[ℚ] K), Real.log (E (s y)) := by
  classical
  let v := ∏ s : (K ≃ₐ[ℚ] K), s y
  have i : IsIntegral ℤ v := by
    apply IsIntegral.prod
    intro s _
    exact hy.map (s.toAlgHom.restrictScalars ℤ)
  have f (g : (K ≃ₐ[ℚ] K)) : g v = v := by
    unfold v
    rw [map_prod]
    exact Equiv.prod_comp (Equiv.mulLeft g) (fun s : (K ≃ₐ[ℚ] K) => s y)
  obtain ⟨a,ha⟩ := fixed v i f
  have nz : v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => by simp [ne]
  have na : a ≠ 0 := by rintro rfl; simp [ha] at nz
  rw [← Real.log_prod (fun s _ => by simp [ne]),← map_prod,← Real.log_abs]
  change 0 ≤ Real.log |E v|
  rw [ha,map_intCast]
  apply Real.log_nonneg
  exact_mod_cast (show (1:ℤ) ≤ |a| by have := abs_pos.mpr na; omega)
end DomTrace

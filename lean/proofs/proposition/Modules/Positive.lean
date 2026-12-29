import Orbit
namespace DomTrace
variable {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
theorem positive (odd : Odd (Nat.card (K ≃ₐ[ℚ] K))) (E : K →+* ℝ)
    (x : K) (hx : IsIntegral ℤ x) (le : ∀ s : K ≃ₐ[ℚ] K, E (s x) ≤ 0)
    (s : K ≃ₐ[ℚ] K) (hs : s x ≠ x) :
    0 < ∑ g : K ≃ₐ[ℚ] K, cost (E (g x)) := by
  classical
  let y := -x
  have hy : IsIntegral ℤ y := hx.neg
  have ne : s y ≠ y := by simp [y,hs]
  have n0 : y ≠ 0 := by intro a; simp [a] at ne
  have n1 : y-1 ≠ 0 := by intro a; simp [sub_eq_zero.mp a] at ne
  have n2 : y-2 ≠ 0 := by intro a; simp [map_ofNat,sub_eq_zero.mp a] at ne
  have nq : y^2-3*y+1 ≠ 0 := fun a => ne (quadFix odd y a s)
  have h0 := normLog E y hy n0
  have h1 := normLog E _ (hy.sub isIntegral_one) n1
  have h2 := normLog E _ (hy.sub (by exact_mod_cast (isIntegral_natCast (R:=ℤ) (B:=K) 2))) n2
  have hq := normLog E _ (((hy.pow 2).sub ((show IsIntegral ℤ (3:K) by
    exact_mod_cast (isIntegral_natCast (R:=ℤ) (B:=K) 3)).mul hy)).add isIntegral_one) nq
  have point (g : K ≃ₐ[ℚ] K) :
      6*Real.log (E (g y)) + 9*Real.log (E (g (y-1))) + 6*Real.log (E (g (y-2))) +
      4*Real.log (E (g (y^2-3*y+1))) < 4*cost (E (g x)) := by
    have az : E (g x) ≠ 0 := by simp [show x ≠ 0 by intro e; simp [e] at hs]
    have pos : 0 < E (g y) := by simp only [y,map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (le g) az)
    have nz (t : K) (ht : t ≠ 0) : E (g t) ≠ 0 := by simp [ht]
    have l := nz _ n1
    have r := nz _ n2
    have q := nz _ nq
    simp only [map_sub,map_one,map_ofNat,map_add,map_pow,map_mul] at l r q ⊢
    have a := scalar _ pos (sub_ne_zero.mp l) (sub_ne_zero.mp r) q
    rw [cost,ite_eq_right az]
    convert a using 1
    simp only [y,map_neg]
    ring
  have tot := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun g _ => point g)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at tot
  linarith
end DomTrace

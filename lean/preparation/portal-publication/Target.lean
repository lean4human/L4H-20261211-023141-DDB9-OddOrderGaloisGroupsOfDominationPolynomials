import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    let dominatingSets := (Finset.univ : Finset (Fin n)).powerset.filter
      (fun S => ∀ v : Fin n, v ∈ S ∨ ∃ u : Fin n, u ∈ S ∧ G.Adj v u)
    let dominationPolynomial : Polynomial ℚ :=
      Finset.sum dominatingSets (fun S => Polynomial.X ^ S.card)
    let groupOrder := Nat.card dominationPolynomial.Gal
    1 < groupOrder ∧ Odd groupOrder

import Target
import Final

open Classical Polynomial in
theorem DomTrace.identify (n : ℕ) (G : SimpleGraph (Fin n)) :
    DomTrace.poly ℚ G =
      ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) =>
        ∀ v : Fin n, v ∈ S ∨ ∃ w ∈ S, G.Adj v w), (X : ℚ[X]) ^ S.card := by
  unfold DomTrace.poly
  apply Finset.sum_congr
  · ext S
    simp only [DomTrace.mem_sets, DomTrace.hit, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and]
  · intro S _
    rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  rintro ⟨n,G,gt,odd⟩
  have ban := DomTrace.obstruction G
  rw [DomTrace.identify n G] at ban
  exact ban gt odd

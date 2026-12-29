import Positive
open Polynomial
namespace DomTrace
variable {V K : Type} [Fintype V] [Field K] [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K]

theorem exchange {α β : Type} [Fintype β] (r : Multiset α) (f : α → β → ℝ) :
    (r.map (fun x => ∑ g, f x g)).sum = ∑ g, (r.map (fun x => f x g)).sum := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons x r ih => simp only [Multiset.map_cons,Multiset.sum_cons,ih,Finset.sum_add_distrib]

theorem lowerOdd (G : SimpleGraph V) (odd : Odd (Nat.card (K ≃ₐ[ℚ] K)))
    (E : K →+* ℝ) (h : (poly K G).Splits) (s : K ≃ₐ[ℚ] K)
    (non : ∃ x ∈ (poly K G).roots, s x ≠ x) :
    0 < ((poly ℝ G).roots.map cost).sum := by
  classical
  let r := (poly K G).roots
  let f := fun (x : K) (g : K ≃ₐ[ℚ] K) => cost (E (g x))
  have pos (x : K) (hx : x ∈ r) (u : K ≃ₐ[ℚ] K) (ne : u x ≠ x) :
      0 < ∑ g, f x g := positive odd E x (integral G hx) (npos G h E hx) u ne
  have nn (x : K) (hx : x ∈ r) : 0 ≤ ∑ g, f x g := by
    by_cases e : ∀ u : K ≃ₐ[ℚ] K, u x = x
    · obtain ⟨a,ha⟩ := fixed x (integral G hx) e
      have l : E x ≤ 0 := npos G h E hx 1
      have ne := not_one G hx
      rw [ha,map_intCast] at l
      have b : a ≤ 0 := by exact_mod_cast l
      have c : a ≠ -1 := by rintro rfl; exact ne (by simpa using ha)
      apply Finset.sum_nonneg
      intro g _
      unfold f cost
      rw [e g,ha,map_intCast]
      by_cases az : a = 0
      · simp [az]
      have z : (a:ℝ) ≤ -2 := by exact_mod_cast (show a ≤ -2 by omega)
      rw [ite_eq_right (by linarith)]
      nlinarith
    push Not at e
    obtain ⟨u,ne⟩ := e
    exact (pos x hx u ne).le
  obtain ⟨x,hx,ne⟩ := non
  have lb : 0 < (r.map (fun y => ∑ g, f y g)).sum := by
    refine (pos x hx s ne).trans_le (Multiset.single_le_sum ?_ _ (Multiset.mem_map_of_mem _ hx))
    intro v hv
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hv
    exact nn y hy
  rw [exchange r f] at lb
  by_contra! bad
  apply lb.not_ge
  apply Finset.sum_nonpos
  intro g _
  rw [← move G h E,Multiset.map_map] at bad
  have q : r.map g = r := permute G h g
  change (r.map ((cost ∘ E) ∘ g)).sum ≤ 0
  rw [← Multiset.map_map,q]
  exact bad

theorem obstruction (G : SimpleGraph V) (gt : 1 < Nat.card (poly ℚ G).Gal)
    (odd : Odd (Nat.card (poly ℚ G).Gal)) : False := by
  classical
  let p := poly ℚ G
  let K := p.SplittingField
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  obtain ⟨E⟩ := realOdd p odd
  have sp : (poly K G).Splits := by
    rw [← poly_map G (algebraMap ℚ K)]
    exact SplittingField.splits p
  have hs : (poly ℝ G).Splits := by rw [← poly_map G E]; exact sp.map E
  have nt : Nontrivial p.Gal := by
    apply Fintype.one_lt_card_iff_nontrivial.mp
    rw [← Nat.card_eq_fintype_card]
    exact gt
  obtain ⟨s,h⟩ := exists_ne (1 : p.Gal)
  exact (upper G hs).not_gt (lowerOdd G odd E sp s (moved G s h))
end DomTrace

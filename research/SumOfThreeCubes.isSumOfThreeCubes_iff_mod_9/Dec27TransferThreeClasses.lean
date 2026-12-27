import Dec27TransferArc

/-! Lower bound on the common norm for just three of the prescribed lifts. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {p H T G a c x y i j : ℤ} {k : ℕ}

theorem Arc.pair_lower (hp : 3<p) (pg : p∣G) (ij : i < j) (ji : j-i≤2)
    (ga : 0<G) (hh : 0<H) (ht : 1≤T)
    (w : Arc p G H T i a x) (u : Arc p G H T j c y) (dv : G∣x-y) :
    36*T^4*G^2≤H :=
  archimedean_gap hh ht ga w.nonneg u.nonneg w.norm u.norm w.bound u.bound
    (Arc.distinct hp pg ij ji ga w u) dv

/-- Three particular choices of the sum force a height growing with the
fourth power of the angular precision. -/
theorem three_classes (pr : Prime p) (hp : 3<p) (hh : 0<H) (ht : 1≤T) (dh : p∣H)
    (h : ∀ i : ℤ, 0 ≤ i → i≤2 →
      ∃ X Z : ℤ, X^2-X*Z+Z^2=H ∧ X+Z ≡ 1+i*p^(k+1) [ZMOD p^(k+2)] ∧
        T^2*(X+Z)^2≤H) : 36*T^4*(p^(k+1))^2≤H := by
  have a (i : ℤ) (lo : 0 ≤ i) (hi : i≤2) : ∃ s x : ℤ, Arc p (p^(k+1)) H T i s x := by
    obtain ⟨X,Z,n,e,b⟩ := h i lo hi
    rw [pow_succ' p (k+1)] at e
    exact ⟨X+Z,|X-Z|,abs_nonneg _,by rw [sq_abs];linear_combination 4*n,e,b⟩
  have pg : p∣p^(k+1) := dvd_pow_self _ (Nat.succ_ne_zero k)
  have ga : 0<p^(k+1) := pow_pos (by omega) _
  have nt : ¬p∣2 := fun h => not_le_of_gt (show 2<p by omega) (Int.le_of_dvd (by decide) h)
  have ct : IsCoprime (p^(k+1)) 3 := (pr.coprime_iff_not_dvd.mpr
    (fun h => not_le_of_gt hp (Int.le_of_dvd (by decide) h))).pow_left
  obtain ⟨_,_,u⟩ := a 0 (by decide) (by decide)
  obtain ⟨_,_,v⟩ := a 1 (by decide) (by decide)
  obtain ⟨_,_,w⟩ := a 2 (by decide) (by decide)
  rcases three_square_unit pr nt (u.unit pr pg dh) (u.compare ct v) (u.compare ct w)
    with e|e|e
  · exact Arc.pair_lower hp pg (by decide) (by decide) ga hh ht u v e
  · exact Arc.pair_lower hp pg (by decide) (by decide) ga hh ht u w e
  exact Arc.pair_lower hp pg (by decide) (by decide) ga hh ht v w e

#print axioms three_classes

end ThreeCubesResearch.ResidualTransfer

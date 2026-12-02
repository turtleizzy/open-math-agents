import UniformLocalCenterCriterion

/-! Transferring finite tangent values through the exact endpoint scalars
in a two-endpoint splice. -/
namespace ThreeCubesResearch.UniformPrimeProgressions
open CubicPath TangentPencil TangentLifts

theorem scaled_endpoint {m g : ℕ} {n e b : ℤ} {Q X : Point ℤ}
    (h : ∀ i, b*Q i≡X i [ZMOD (m:ℤ)]) (hb : IsCoprime (m:ℤ) b)
    (hX : Admits n X g (b*e) m) : Admits n Q g e m := by
  obtain ⟨V,hV,hv3,hd⟩ := hX
  have w : reduce m X=scale (b:ZMod m) (reduce m Q) := by
    funext i
    have z := (ZMod.intCast_eq_intCast_iff ..).2 (h i).symm
    simpa [reduce,scale] using z
  have bu : IsUnit (b:ZMod m) := (ZMod.coe_int_isUnit_iff_isCoprime ..).2 hb
  have law (S : Point (ZMod m)) (s : ZMod m) :
      mix (n:ZMod m) (scale s S) V=s^2*mix (n:ZMod m) S V := by unfold mix scale; ring
  have lin (S : Point (ZMod m)) (s : ZMod m) :
      third (n:ZMod m) (scale s S) V 3=s*third (n:ZMod m) S V 3 := by
    unfold third mix scale; ring
  rw [w,law] at hV
  rw [w,lin] at hd
  refine ⟨V,(bu.pow 2).mul_right_inj.1 (hV.trans (mul_zero _).symm),hv3,bu.mul_right_inj.1 ?_⟩
  push_cast at hd
  linear_combination hd

/-- At an on-surface point with individual denominator coprimality, the
joint numerator primitivity needs attention only at the primes of n. -/
theorem primitive_from_bad_primes {n : ℤ} {Q : Point ℤ} (hQ : On n Q)
    (hc : ∀ i : Fin 3, IsCoprime (Q 3) (Q i.castSucc))
    (hn : ∀ p : ℕ, p.Prime → (p:ℤ)∣n → ∃ i : Fin 3, ¬(p:ℤ)∣Q i.castSucc) :
    PrimitiveNumerators Q := by
  intro p hp
  by_contra! all
  let pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  have dv (i : Fin 3) : (p:ℤ)∣(Q i.castSucc)^3 := dvd_pow (all i) (by decide)
  have prod : (p:ℤ)∣n*(Q 3)^3 := hQ ▸ dvd_add (dvd_add (dv 0) (dv 1)) (dv 2)
  rcases pr.dvd_mul.1 prod with dn|dd
  · obtain ⟨j,hj⟩ := hn p hp dn
    exact hj (all j)
  · exact pr.not_isUnit ((hc 0).isUnit_of_dvd' (pr.dvd_of_dvd_pow dd) (all 0))

#print axioms scaled_endpoint
#print axioms primitive_from_bad_primes
end ThreeCubesResearch.UniformPrimeProgressions

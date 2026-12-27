import Dec27MxSupport
import InertPrimeCancellation

/-! Signed auxiliary primes, with no restriction on the unit residue. -/
namespace ThreeCubesResearch.GUCone.Approx

structure Inert (p : ℤ) : Prop where
  prime : p.natAbs.Prime
  rem : p.natAbs%3=2

variable {p a m b d : ℤ}

theorem Inert.ne (h : Inert p) : p≠0 := by
  have := h.prime.two_le
  omega

theorem Inert.coprime (h : Inert p) (ha : a≠0) (hpa : |a| < |p|) : IsCoprime p a := by
  rw [Int.isCoprime_iff_nat_coprime,h.prime.coprime_iff_not_dvd]
  rw [←Int.natCast_natAbs,←Int.natCast_natAbs] at hpa
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

theorem Inert.cube (h : Inert p) (a : ℤ) : ∃ t : ℤ, t^3 ≡ a [ZMOD p] := by
  let : Fact p.natAbs.Prime := ⟨h.prime⟩
  obtain ⟨t,ht⟩ := (InertPrimeCancellation.cube_bijective h.rem).surjective (a:ZMod p.natAbs)
  refine ⟨t.val,?_⟩
  apply Int.ModEq.of_dvd (n:=(p.natAbs:ℤ)) (by simp)
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using ht)

private theorem signed_aux (hm : m≠0) (h3 : 3∣m) (h : IsCoprime m a)
    (ha : a≡-1 [ZMOD 3]) (B : ℤ) :
    ∃ p : ℤ, Inert p ∧ |B| < |p| ∧ p ≡ a [ZMOD m] := by
  have hc : IsCoprime a (m.natAbs:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact Int.isCoprime_iff_nat_coprime.mp h.symm
  obtain ⟨p,hp,pp,eq⟩ := Nat.forall_exists_prime_gt_and_zmodEq B.natAbs (by omega) hc
  have em : (p:ℤ)≡a [ZMOD m] := eq.of_dvd (by simp)
  have h0 := (em.of_dvd h3).trans ha
  unfold Int.ModEq at h0
  exact ⟨p,⟨by simpa using pp,by omega⟩,by rw [←Int.natCast_natAbs,abs_of_nonneg (Int.natCast_nonneg _)];omega,em⟩

theorem signed_prime (hm : m≠0) (h3 : 3∣m) (h : IsCoprime m a) (B : ℤ) :
    ∃ p : ℤ, Inert p ∧ |B| < |p| ∧ p ≡ a [ZMOD m] := by
  obtain ⟨x,y,e⟩ := coprime_factor h h3
  have h0 : ¬3∣a := by
    rintro ⟨z,rfl⟩
    rw [show x*3+y*(3*z)=3*(x+y*z) by ring] at e
    omega
  by_cases ha : a≡-1 [ZMOD 3]
  · exact signed_aux hm h3 h ha B
  have hn : -a≡-1 [ZMOD 3] := by unfold Int.ModEq at *;omega
  have hu : IsCoprime m (-a) := by
    obtain ⟨u,v,eq⟩ := h
    exact ⟨u,-v,by linear_combination eq⟩
  obtain ⟨p,hp,hB,eq⟩ := signed_aux hm h3 hu hn B
  exact ⟨-p,⟨by simpa using hp.prime,by simpa using hp.rem⟩,
    by simpa using hB,by simpa using eq.neg⟩

#print axioms signed_prime
end ThreeCubesResearch.GUCone.Approx

import Dec27RaySmooth

/-! One row passing all the powers of each of its two growing primes. -/
namespace ThreeCubesResearch.RayConic
open GUCone.Approx

variable {U n S s x z m : ℤ}

theorem upgrade (hm : 3 ∣ m) (h : x^3+(1-x)^3+z^3 ≡ n [ZMOD m])
    (hS : S ≡ z+1 [ZMOD m]) (hs : s ≡ 1 [ZMOD m])
    (co : IsCoprime m U) (hv : U*s ∣ n-S^3) : 3*U*s ∣ n-S^3 := by
  have h3 : 3 ∣ n-S^3 := by
    obtain ⟨u,hu⟩ := (h.of_dvd hm).dvd
    obtain ⟨v,hv⟩ := ((hS.pow 3).of_dvd hm).dvd
    exact ⟨u+v+x^2-x-z^2-z,by linear_combination hu+hv⟩
  have hc := co.of_isCoprime_of_dvd_left hm
  have hc' : IsCoprime 3 s :=
    coprime_mod (hs.of_dvd hm) ⟨0,1,by ring⟩
  rw [mul_assoc]
  exact (hc.mul_right hc').mul_dvd h3 hv

theorem local_row (hm : 3 ∣ m) (h : x^3+(1-x)^3+z^3 ≡ n [ZMOD m])
    (hS : S ≡ z+1 [ZMOD m]) (hs : s ≡ 1 [ZMOD m])
    (co : IsCoprime m U) (hv : U*s ∣ n-S^3) (hu : IsCoprime U (2*n))
    (hd : U ∣ s) (he : ∃ j : ℕ, s ∣ U^j) :
    s ∣ n-(S-s)^3 ∧ ∀ i : ℕ, ∃ y : ℤ,
      y^3+(s-y)^3+(S-s)^3 ≡ n [ZMOD m*s^i] := by
  constructor
  · obtain ⟨j,hj⟩ := hv
    exact ⟨U*j+3*S^2-3*S*s+s^2,by linear_combination hj⟩
  intro i
  obtain ⟨j,hj⟩ := he
  have hz : S-s ≡ z [ZMOD m] := by simpa using hS.sub hs
  obtain ⟨y,hy⟩ := combine co hs hz h hu hd (upgrade hm h hS hs co hv) (j*i)
  refine ⟨y,hy.of_dvd ?_⟩
  rw [pow_mul]
  exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd hj _)

theorem transfer_unit {q : ℤ} (hm : 6 ∣ m) (hs : q^2 ≡ 1 [ZMOD m]) :
    IsCoprime (q^2) 6 :=
  (coprime_mod (hs.of_dvd hm) ⟨0,1,by ring⟩).symm

#print axioms local_row
end ThreeCubesResearch.RayConic

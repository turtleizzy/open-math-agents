import RadialGridSieve

/-! On a fixed flex plane the binary cubic has a linear and a quadratic
factor. At all good denominator primes the two branches produce integral
points on fixed Mordell curves. -/
namespace ThreeCubesResearch.RadialPrimePowerSlice

abbrev quad (A B C u h : ℤ) := A*u^2+B*u*h+C*h^2
abbrev disc (A B C : ℤ) := B^2-4*A*C

theorem mordell_branches {p e : ℕ} (hp : p.Prime) {A B C u h n : ℤ}
    (leading : ¬(p:ℤ)∣A) (primitive : ¬((p:ℤ)∣u ∧ (p:ℤ)∣h))
    (he : h*quad A B C u h=((p:ℤ)^e)^3*n) :
    let P := (p:ℤ)^e
    (∃ d k : ℤ, d*k=n ∧ h=P^3*d ∧ quad A B C u h=k ∧
      (disc A B C*d^2*(2*A*u+B*h))^2 =
        (disc A B C*d^2*P^2)^3+4*A*k*(disc A B C*d^2)^2) ∨
    (∃ k : ℤ, h*k=n ∧ quad A B C u h=P^3*k ∧
      (4*A*k*(2*A*u+B*h))^2 = (4*A*k*P)^3+16*A^2*disc A B C*n^2) := by
  dsimp only
  let P : ℤ := (p:ℤ)^e
  have pi : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have p0 := pow_ne_zero 3 (pow_ne_zero e pi.ne_zero)
  have dv : P^3∣h*quad A B C u h := ⟨n,he⟩
  have discEq : (2*A*u+B*h)^2=4*A*quad A B C u h+disc A B C*h^2 := by dsimp [quad,disc];ring
  by_cases hd : (p:ℤ)∣h
  · have qu : ¬(p:ℤ)∣quad A B C u h := by
      intro qd
      have term : (p:ℤ)∣A*u^2 := by
        obtain ⟨t,ht⟩ := hd
        obtain ⟨s,hs⟩ := qd
        refine ⟨s-B*u*t-C*(p:ℤ)*t^2,?_⟩
        dsimp [quad] at hs;rw [ht] at hs;linear_combination hs
      rcases pi.dvd_mul.mp term with bad|sq
      · exact leading bad
      · exact primitive ⟨pi.dvd_of_dvd_pow sq,hd⟩
    obtain ⟨d,dh⟩ := ((pi.coprime_iff_not_dvd.mpr qu).pow_left (m:=e)).pow_left.dvd_of_dvd_mul_right dv
    have kN : d*quad A B C u h=n := by
      apply mul_left_cancel₀ p0
      change ((p:ℤ)^e)^3*(d*quad A B C u h)=((p:ℤ)^e)^3*n
      calc
        _ = h*quad A B C u h := by rw [dh];ring
        _ = _ := he
    refine .inl ⟨d,_,kN,dh,rfl,?_⟩
    change h=P^3*d at dh
    change (disc A B C*d^2*(2*A*u+B*h))^2=(disc A B C*d^2*P^2)^3+_
    linear_combination (disc A B C*d^2)^2*discEq +
      (disc A B C)^3*d^4*(h+P^3*d)*dh
  · obtain ⟨k,hk⟩ := ((pi.coprime_iff_not_dvd.mpr hd).pow_left (m:=e)).pow_left.dvd_of_dvd_mul_left dv
    have kn : h*k=n := by
      apply mul_left_cancel₀ p0
      rw [hk] at he;linear_combination he
    refine .inr ⟨k,kn,hk,?_⟩
    change quad A B C u h=P^3*k at hk
    change (4*A*k*(2*A*u+B*h))^2=(4*A*k*P)^3+_
    rw [←kn]
    linear_combination (4*A*k)^2*discEq+64*A^3*k^2*hk

#print axioms mordell_branches
end ThreeCubesResearch.RadialPrimePowerSlice

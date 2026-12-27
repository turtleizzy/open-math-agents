import Dec27OrderTable
import Dec26DivideExact

/-! Integrality of the two coordinates recovered from a cubic multiplication table. -/

namespace ThreeCubesResearch.CubicOrder
open EisensteinResidual

theorem clear_pair {d p q : ℤ} (hd : d ≠ 0) (hs : d ∣ p+q)
    (hn : d^2 ∣ p^2-p*q+q^2) : d ∣ p ∧ d ∣ q := by
  obtain ⟨s,es⟩ := hs
  obtain ⟨k,ek⟩ := hn
  let B : Eis := ⟨p-q,-(p-q)⟩
  have sub : d ∣ p-q := by
    have dz : d^2 ∣ NormDivision.sum B := by simp [NormDivision.sum,B]
    have dn : d^2 ∣ B.norm := by
      rw [norm_formula]
      change d^2 ∣ (p-q)^2-(p-q)*(-(p-q))+(-(p-q))^2
      exact ⟨4*k-s^2,by linear_combination 4*ek - (p+q+d*s)*es⟩
    exact (NormDivision.square_division hd dz dn).1
  obtain ⟨t,et⟩ := sub
  have he : 4*k = s^2+3*t^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination -4*ek + (p+q+d*s)*es + 3*(p-q+d*t)*et
  obtain ⟨m,hm⟩ := Int.prime_two.dvd_of_dvd_pow
    (show 2∣(s+t)^2 from ⟨2*k+s*t-t^2,by linear_combination -he⟩)
  have hp : d ∣ p := ⟨m,by
    apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
    linear_combination es + et + d*hm⟩
  exact ⟨hp,(dvd_add_right hp).mp ⟨s,es⟩⟩

namespace Table
variable (t : Table)

theorem ramified : 3 ∣ t.N ↔ 3 ∣ t.L := by
  have h : 3 ∣ t.N-t.L := by
    refine ⟨(-2*(t.A-t.C)+3*(t.b+t.h))*(t.b+t.h)-t.A*t.C-t.e*t.f+t.f^2,?_⟩
    unfold N L A C e
    ring
  omega

theorem integral (ht : t.Good) (hl : t.L≠0) :
    (3*t.L ∣ t.p ∧ 3*t.L ∣ t.q) ↔ (3 ∣ t.L ∧ t.L ∣ 3*t.H) := by
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    constructor
    · apply t.ramified.mp
      refine ⟨x^2-x*y+y^2,?_⟩
      apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℤ)≠0) (pow_ne_zero 2 hl))
      have h := t.pair_norm
      rw [hx,hy] at h
      linear_combination -h
    · have h := t.pair_sum ht
      rw [hx,hy] at h
      exact ⟨x+y,by apply mul_left_cancel₀ (by decide : (3:ℤ)≠0); linear_combination -h⟩
  · rintro ⟨h,⟨s,hs⟩⟩
    obtain ⟨k,hk⟩ := t.ramified.mpr h
    refine clear_pair (mul_ne_zero (by decide : (3:ℤ)≠0) hl) ?_ ?_
    · exact ⟨s,by linear_combination t.pair_sum ht + 3*hs⟩
    · exact ⟨k,by linear_combination t.pair_norm + 3*t.L^2*hk⟩

theorem recover (ht : t.Good) (hl : t.L≠0) (h3 : 3 ∣ t.L) (hs : t.L ∣ 3*t.H) :
    ∃ x y : ℤ, t.D=x^3+y^3 ∧ t.p=3*t.L*x ∧ t.q=3*t.L*y := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := (t.integral ht hl).mpr ⟨h3,hs⟩
  refine ⟨x,y,?_,hx,hy⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero (by decide : (3:ℤ)≠0) hl))
  have h := t.pair_cube ht
  rw [hx,hy] at h
  linear_combination -h

theorem small (ht : t.Good) (hl : t.L=3 ∨ t.L=9) :
    ∃ x y : ℤ, t.D=x^3+y^3 := by
  have hs : t.L ∣ 3*t.H := by
    rcases hl with h|h
    · exact ⟨t.H,by rw [h]⟩
    · obtain ⟨m,hm⟩ : 3 ∣ t.A-t.C := Int.prime_three.dvd_of_dvd_pow
        (show 3 ∣ (t.A-t.C)^2 from ⟨3-t.A*t.C,by unfold L at h; linear_combination h⟩)
      obtain ⟨k,hk⟩ : 3 ∣ t.C := Int.prime_three.dvd_of_dvd_pow
        (show 3 ∣ t.C^2 from ⟨1-m^2-m*t.C,by
          unfold L at h
          apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
          linear_combination h - (t.A+2*t.C+3*m)*hm⟩)
      have ha : t.A=3*(k+m) := by omega
      refine ⟨3*((k+m)^2*t.b+(k+m)*k*(t.g+t.h)+k^2*t.c),?_⟩
      rw [h]
      unfold H
      rw [ha,hk]
      ring
  obtain ⟨x,y,h,_⟩ := t.recover ht (by omega) (by omega) hs
  exact ⟨x,y,h⟩

#print axioms integral
#print axioms small
end Table
end ThreeCubesResearch.CubicOrder

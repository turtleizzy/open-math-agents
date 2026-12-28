import Dec27IDSecantClear

/-! Formula for the integral output on the prescribed pair sum. -/
namespace ThreeCubesResearch.ID.Secant

variable {d a c U V r s n z w : ℤ}

theorem identity (h : d*r*s=U^2+U*V+V^2) :
    4*(Z d U V r)^3-d*(W d U V r s)^2=4*V^3-d*(s-(U-V)*r)^2 := by
  unfold Z W
  linear_combination -4*(d*r^2-U-2*V)*h

theorem from_pair (hd : Odd d) (he : 4*z^3-3*d*w^2=4*n+d^3) :
    ∃ x y : ℤ, x^3+y^3+z^3=n ∧ x+y= -d ∧ x-y=w := by
  have hw : Odd w := by
    apply Int.odd_iff.mpr
    by_contra hh
    obtain ⟨k,hk⟩ := show 2∣w by omega
    have hh : 2∣d^3 := ⟨2*z^3-6*d*k^2-2*n,by rw [hk] at he;linear_combination -he⟩
    have ho := Int.odd_iff.mp (show Odd (d^3) from hd.pow)
    omega
  obtain ⟨u,hu⟩ := hd
  obtain ⟨v,hv⟩ := hw
  refine ⟨v-u,-v-u-1,?_,by omega,by omega⟩
  rw [hu,hv] at he
  apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
  linear_combination he

theorem integral (ht : a*c≠0) (hd : Odd d)
    (hm : IsCoprime (U-V) (3*a*c)) (hc : IsCoprime (3*a) c)
    (h : d*r*s=U^2+U*V+V^2) (hv : 3*a^2∣V) (hu : c^2∣U)
    (hf : 9*a^3∣s-(U-V)*r) (he : c^3∣s+(U-V)*r)
    (hl : 4*V^3-d*(s-(U-V)*r)^2=27*(a*c)^6*(4*n+d^3)) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n ∧ x+y= -d ∧
      Z d U V r=3*(a*c)^2*z ∧ W d U V r s=9*(a*c)^3*(x-y) := by
  obtain ⟨⟨z,hz⟩,⟨w,hw⟩⟩ := clear hm hc h hv hu hf he
  have hh := (identity h).trans hl
  rw [hz,hw] at hh
  have hr : 4*z^3-3*d*w^2=4*n+d^3 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (27:ℤ)≠0 by decide) (pow_ne_zero 6 ht))
    linear_combination hh
  obtain ⟨x,y,h₁,h₂,h₃⟩ := from_pair hd hr
  exact ⟨x,y,z,h₁,h₂,hz,by rw [h₃,hw]⟩

#print axioms integral

end ThreeCubesResearch.ID.Secant

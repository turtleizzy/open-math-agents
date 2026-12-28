import Dec26GUNormInput

/-! Saturation of the rational multiplier in the quartic equation. -/

namespace ThreeCubesResearch.GUNorm

theorem bezout {i j : ℤ} (cp : IsCoprime i j) :
    ∃ m l : ℤ, m*(i*(i^3-4*j^3))+l*(i^3-j^3)=3 := by
  have ci : IsCoprime i (i^3-j^3) := by
    rw [show i^3-j^3= -(j^3)+i*i^2 by ring]
    exact cp.pow_right.neg_right.add_mul_left_right _
  have cj : IsCoprime j (i^3-j^3) := by
    rw [show i^3-j^3=i^3+j*(-j^2) by ring]
    exact cp.symm.pow_right.add_mul_left_right _
  obtain ⟨a,b,e⟩ := ci.mul_left (cj.pow_left (m:=3))
  exact ⟨-a,a*i+3*b,by linear_combination 3*e⟩

theorem integral_square {r : ℚ} {m : ℤ} (h : 3*r^2=m) : ∃ w : ℤ, r=w := by
  have nd : (r.den:ℚ)≠0 := by exact_mod_cast r.den_ne_zero
  have e : 3*r.num^2=m*(r.den:ℤ)^2 := by
    apply (Int.cast_inj (α:=ℚ)).mp
    push_cast
    rw [←Rat.num_div_den r] at h
    field_simp at h
    linear_combination h
  have dv : (r.den:ℤ)^2∣3 :=
    r.isCoprime_num_den.symm.pow.dvd_of_dvd_mul_right ⟨m,by rw [e,mul_comm]⟩
  have lb : (r.den:ℤ)^2≤3 := Int.le_of_dvd (by decide) dv
  have np : (0:ℤ)<r.den := by exact_mod_cast r.den_pos
  have eq : (r.den:ℤ)=1 := by nlinarith
  exact ⟨r.num,by rw [←Rat.num_div_den r,show r.den=1 by omega];simp⟩

theorem multiplier {i j t k n : ℤ} (cp : IsCoprime i j) {r : ℚ}
    (h1 : (i:ℚ)*(i^3-4*j^3)*r^2=t*(t^3+4*n))
    (h2 : ((i:ℚ)^3-j^3)*r^2=k*(t^3+n)) : ∃ w : ℤ, r=w := by
  obtain ⟨m,l,e⟩ := bezout cp
  have e' : (m:ℚ)*(i*(i^3-4*j^3))+l*(i^3-j^3)=3 := by exact_mod_cast e
  apply integral_square (m:=m*(t*(t^3+4*n))+l*(k*(t^3+n)))
  push_cast
  linear_combination (m:ℚ)*h1+(l:ℚ)*h2-r^2*e'

#print axioms multiplier
end ThreeCubesResearch.GUNorm

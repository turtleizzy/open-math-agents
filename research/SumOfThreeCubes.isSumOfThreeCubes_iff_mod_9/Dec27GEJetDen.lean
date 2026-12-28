import Dec27IDGeneralRational

/-! A rational jet with integral offsets and integral output forces
the cube of the multiplier denominator to divide its level. -/
namespace ThreeCubesResearch.ID.Translate

variable {n X Y Z x y z : ℤ} {A B C d : ℚ}

theorem RationalJet.den_cube (h : RationalJet n A B C X Y Z d)
    (hx : (x:ℚ)=X+d*A) (hy : (y:ℚ)=Y+d*B) (hz : (z:ℚ)=Z+d*C) :
    (d.den:ℤ)^3∣n := by
  have hq : d^3*n=((x:ℚ)-X)^3+((y:ℚ)-Y)^3+((z:ℚ)-Z)^3 := by
    rw [hx,hy,hz]
    linear_combination -d^3*h.source
  have hd : (d.den:ℚ)≠0 := by exact_mod_cast d.den_ne_zero
  have he : (d.num:ℚ)^3*n=(d.den:ℚ)^3*(((x:ℚ)-X)^3+((y:ℚ)-Y)^3+((z:ℚ)-Z)^3) := by
    rw [←d.num_div_den] at hq
    field_simp at hq
    linear_combination hq
  have hi : d.num^3*n=(d.den:ℤ)^3*((x-X)^3+(y-Y)^3+(z-Z)^3) := by exact_mod_cast he
  have hp : IsCoprime ((d.den:ℤ)^3) (d.num^3) := d.isCoprime_num_den.symm.pow_left.pow_right
  exact hp.dvd_of_dvd_mul_left ⟨_,hi⟩

#print axioms RationalJet.den_cube
end ThreeCubesResearch.ID.Translate

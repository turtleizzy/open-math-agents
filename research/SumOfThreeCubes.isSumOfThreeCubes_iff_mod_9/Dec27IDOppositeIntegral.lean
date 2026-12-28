import Dec27IDOpposite

/-! Integral output forces two rational parameters to be integers.
The remaining slope can only have a cube divisor of n as denominator cubed. -/
namespace ThreeCubesResearch.ID.Opposite

private theorem of_monic {p q : ℤ} {j : ℕ} (hq : IsCoprime p q)
    (hd : q∣p^j) : ∃ a : ℤ, (p:ℚ)/q=a := by
  obtain h|h := Int.isUnit_iff.mp (hq.symm.pow_right.isUnit_of_dvd hd)
  · exact ⟨p,by rw [h];simp⟩
  · exact ⟨-p,by rw [h];push_cast;ring⟩

private theorem sum_num_div {p q X u n : ℤ} (hc : IsCoprime p q) (hq : q≠0)
    (h : ((p:ℚ)/q)^3*(((p:ℚ)/q+X)^3-(3*((p:ℚ)/q)+2*X)*u)=
      n*(2*((p:ℚ)/q)+X)^3) : ∃ a : ℤ, (p:ℚ)/q=a := by
  have hq' : (q:ℚ)≠0 := by exact_mod_cast hq
  field_simp at h
  have he : p^3*((p+X*q)^3-(3*p+2*X*q)*u*q^2)=n*(2*p+X*q)^3*q^3 := by
    have he' : (p:ℚ)^3*((p+X*q)^3-(3*p+2*X*q)*u*(q:ℚ)^2)=
        (n:ℚ)*(2*p+X*q)^3*(q:ℚ)^3 := by linear_combination h
    exact_mod_cast he'
  apply of_monic (j:=6) hc
  exact ⟨n*(2*p+X*q)^3*q^2+p^3*(3*p+2*X*q)*u*q-
    p^3*(3*p^2*X+3*p*X^2*q+X^3*q^2),by linear_combination he⟩

private theorem third_num_div {p q s z n : ℤ} (hc : IsCoprime p q) (hq : q≠0)
    (h : ((p:ℚ)/q)^4=2*(z:ℚ)*((p:ℚ)/q)^3-((s:ℚ)^3+2*n)*((p:ℚ)/q)-
      (z:ℚ)*((s:ℚ)^3-n)) : ∃ a : ℤ, (p:ℚ)/q=a := by
  have hq' : (q:ℚ)≠0 := by exact_mod_cast hq
  field_simp at h
  have he : p^4=2*z*p^3*q-(s^3+2*n)*p*q^3-z*(s^3-n)*q^4 := by
    have he' : (p:ℚ)^4=2*(z:ℚ)*p^3*q-((s:ℚ)^3+2*n)*p*(q:ℚ)^3-
        (z:ℚ)*((s:ℚ)^3-n)*(q:ℚ)^4 := by linear_combination h
    exact_mod_cast he'
  exact of_monic (j:=4) hc ⟨2*z*p^3-(s^3+2*n)*p*q^2-z*(s^3-n)*q^3,by linear_combination he⟩

variable {n x y z : ℤ} {m s d c : ℚ}

theorem Data.sum_int (b : Data n x y z m s d c) : ∃ a : ℤ, s=a := by
  have hq : (s.den:ℤ)≠0 := by exact_mod_cast s.den_ne_zero
  rw [←s.num_div_den]
  have h := sum_num_div (X:=x+y) (u:=x^2-x*y+y^2) (n:=n) s.isCoprime_num_den hq
  push_cast at h
  rw [s.num_div_den] at h ⊢
  exact h b.monic_sum

theorem Data.third_int (b : Data n x y z m s d c) : ∃ a : ℤ, c=a := by
  obtain ⟨a,ha⟩ := b.sum_int
  have hq : (c.den:ℤ)≠0 := by exact_mod_cast c.den_ne_zero
  have h := third_num_div (s:=a) (z:=z) (n:=n) c.isCoprime_num_den hq
  push_cast at h
  rw [c.num_div_den,←ha] at h
  exact h b.monic_third

theorem den_cube {t : ℚ} {n u : ℤ} (h : (n:ℚ)*t^3=u) : (t.den:ℤ)^3∣n := by
  let p := t.num
  let q : ℤ := t.den
  have hc : IsCoprime p q := t.isCoprime_num_den
  have hq : (q:ℚ)≠0 := by unfold q;exact_mod_cast t.den_ne_zero
  have he : n*p^3=u*q^3 := by
    have hr : (p:ℚ)/q=t := by unfold p q;push_cast;exact t.num_div_den
    rw [←hr] at h
    field_simp at h
    rw [mul_comm u]
    exact_mod_cast h
  apply hc.symm.pow_left.pow_right.dvd_of_dvd_mul_right (z:=p^3)
  exact ⟨u,by linear_combination he⟩

theorem Data.slope_den (b : Data n x y z m s d c) : ((m+2).den:ℤ)^3∣n := by
  obtain ⟨a,ha⟩ := b.sum_int
  apply den_cube (u:=(a+(x+y))^3-(3*a+2*(x+y))*(x^2-x*y+y^2))
  push_cast
  rw [←ha]
  exact b.norm.symm

#print axioms Data.sum_int
#print axioms Data.third_int
#print axioms Data.slope_den

end ThreeCubesResearch.ID.Opposite

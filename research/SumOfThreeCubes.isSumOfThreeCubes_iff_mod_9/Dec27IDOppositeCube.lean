import Dec27IDOppositeIntegral

/-! The denominator of the remaining rational difference is controlled
by a cube dividing the integral sum. -/
namespace ThreeCubesResearch.ID.Opposite

variable {n x y z : ℤ} {m s d c : ℚ}

theorem Data.diff_relation (b : Data n x y z m s d c) :
    s*d*(d^2-9*s^2)= -12*((x:ℚ)-y)*(s^3-n-2*c^3) := by
  linear_combination d*(shifted b.source b.line)-4*(s^3-n-2*c^3)*b.sub

private theorem denominator {a p q t : ℤ} (hq : q≠0) (hc : IsCoprime p q)
    (he : (a:ℚ)*(p/q)*((p/q:ℚ)^2-9*a^2)=t) : q^3∣a := by
  have hq' : (q:ℚ)≠0 := by exact_mod_cast hq
  field_simp at he
  have hi : a*(p*(p^2-9*a^2*q^2))=q^3*t := by
    have hi' : (a:ℚ)*(p*((p:ℚ)^2-9*(a:ℚ)^2*q^2))=(q:ℚ)^3*t := by linear_combination he
    exact_mod_cast hi'
  have hit : IsCoprime (p^2-9*a^2*q^2) q := by
    obtain ⟨u,v,h⟩ := (show IsCoprime (p^2) q from hc.pow_left)
    exact ⟨u,v+9*u*a^2*q,by linear_combination h⟩
  exact (hc.mul_left hit).symm.pow_left.dvd_of_dvd_mul_right ⟨t,hi⟩

theorem Data.diff_den (b : Data n x y z m s d c) :
    ∃ a : ℤ, s=a ∧ (d.den:ℤ)^3∣a := by
  obtain ⟨a,ha⟩ := b.sum_int
  obtain ⟨j,hj⟩ := b.third_int
  refine ⟨a,ha,?_⟩
  have hq : (d.den:ℤ)≠0 := by exact_mod_cast d.den_ne_zero
  apply denominator (t:= -12*(x-y)*(a^3-n-2*j^3)) hq d.isCoprime_num_den
  push_cast
  rw [d.num_div_den,←ha,←hj]
  exact b.diff_relation

theorem Data.diff_div_slope (b : Data n x y z m s d c) :
    (d.den:ℤ)∣(m+2).num := by
  let t := m+2
  have ht : (t.den:ℚ)≠0 := by exact_mod_cast t.den_ne_zero
  have hd : (d.den:ℚ)≠0 := by exact_mod_cast d.den_ne_zero
  have h : t*d=3*((x:ℚ)-y) := b.sub
  rw [←t.num_div_den,←d.num_div_den] at h
  field_simp at h
  have he : t.num*d.num=(d.den:ℤ)*(3*(x-y)*t.den) := by
    have he' : (t.num:ℚ)*d.num=(d.den:ℚ)*(3*((x:ℚ)-y)*t.den) := by linear_combination h
    exact_mod_cast he'
  exact d.isCoprime_num_den.symm.dvd_of_dvd_mul_right ⟨_,he⟩

#print axioms Data.diff_relation
#print axioms Data.diff_den
#print axioms Data.diff_div_slope

end ThreeCubesResearch.ID.Opposite

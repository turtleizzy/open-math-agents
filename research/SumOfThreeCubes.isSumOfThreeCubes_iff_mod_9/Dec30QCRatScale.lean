import Dec30QCIncPrimitive

/-! Separating the two input denominators at an integral output. -/
namespace ThreeCubesResearch.QC

namespace Center

def W (n p a : ℤ) := a^2*(2*p^2+3*a)-3*p*n*(p^2+2*a)-3*n^2

structure Scale (n p b c d a s y u : ℤ) : Prop where
  bp : b ≠ 0
  cp : 0 < c
  dp : 0 < d
  bc : IsCoprime b c
  pd : IsCoprime p d
  output : n=s*(s^2-3*s*y+3*y^2)+u^3
  row : Inc (n*(d*c)^3) p (d*b) a ((d*c)*s) ((d*c)*y) ((d*c)*u)
  weight : W (n*(d*c)^3) p a*((d*c)*s)=3*p*(n*(d*c)^3)*(n*(d*c)^3+(d*b)^3)

namespace Scale

variable {n p b c d a s y u : ℤ}

theorem third (hi : Scale n p b c d a s y u) :
    (d*b)^2*u=n*(d*c)^2-(p^2+a)*s := by
  apply mul_left_cancel₀ (mul_ne_zero hi.dp.ne' hi.cp.ne')
  linear_combination hi.row.third

theorem common (hf : Free n) (hi : Scale n p b c d a s y u) : IsCoprime p b := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd
  intro r hr hp hb
  have hp' : (r:ℤ) ∣ p := Int.natAbs_dvd_natAbs.mp (by simpa using hp)
  have hb' : (r:ℤ) ∣ b := Int.natAbs_dvd_natAbs.mp (by simpa using hb)
  have hq : (r:ℤ) ∣ d*b := dvd_mul_of_dvd_right hb' _
  have hr' := Nat.prime_iff_prime_int.mp hr
  have hd : IsCoprime (r:ℤ) (d*c) := (hi.pd.of_isCoprime_of_dvd_left hp').mul_right
    (hi.bc.of_isCoprime_of_dvd_left hb')
  apply hf r hr
  apply (show IsCoprime ((r:ℤ)^3) ((d*c)^3) from hd.pow).dvd_of_dvd_mul_right
  obtain ⟨a₀,ha⟩ := common_h hi.row hr hp' hq
  obtain ⟨p₀,hp₀⟩ := hp'
  obtain ⟨q₀,hq₀⟩ := hq
  have hh := hi.row
  rw [ha,hp₀,hq₀] at hh
  exact common_cube hr' hh

theorem split (hi : Scale n p b c d a s y u) :
    ∃ v : ℤ, p*v=b^3-n*c^3 ∧ 2*p^2+3*a=d^3*v := by
  have he : d^3*(b^3-n*c^3)=p*(2*p^2+3*a) := by linear_combination hi.row.level
  have ht : d^3 ∣ 2*p^2+3*a :=
    hi.pd.symm.pow_left.dvd_of_dvd_mul_left ⟨b^3-n*c^3,he.symm⟩
  obtain ⟨v,hv⟩ := ht
  refine ⟨v,?_,hv⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 hi.dp.ne')
  linear_combination -he-p*hv

theorem primal {v : ℤ} (hi : Scale n p b c d a s y u)
    (hv : p*v=b^3-n*c^3) : IsCoprime p c ∧ IsCoprime v c := by
  obtain ⟨x,y,hxy⟩ := (show IsCoprime (b^3) c from hi.bc.pow_left)
  have hc : IsCoprime (p*v) c :=
    ⟨x,y+x*n*c^2,by linear_combination hxy+x*hv⟩
  exact ⟨hc.of_mul_left_left,hc.of_mul_left_right⟩

theorem square (hi : Scale n p b c d a s y u) :
    ∃ w : ℤ, s=d^2*w ∧ b^2*u=n*c^2-(p^2+a)*w := by
  obtain ⟨v,_,hv⟩ := hi.split
  have hc : IsCoprime d (p^2+a) := by
    obtain ⟨i,j,hij⟩ := (show IsCoprime d (p^2) from hi.pd.symm.pow_right)
    exact ⟨i-j*d^2*v,3*j,by linear_combination hij+j*hv⟩
  have hd : d^2 ∣ s := hc.pow_left.dvd_of_dvd_mul_left
    ⟨n*c^2-b^2*u,by linear_combination hi.third⟩
  obtain ⟨w,hw⟩ := hd
  refine ⟨w,hw,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hi.dp.ne')
  linear_combination hi.third-(p^2+a)*hw

#print axioms common
#print axioms split
#print axioms square

end Scale

end Center

end ThreeCubesResearch.QC

import Dec30QCRatBack
import Dec30QCRatNorm

/-! Exact input and output equivalences for the divisor parameterization. -/
namespace ThreeCubesResearch.QC

namespace Center

open SumOfThreeCubes

variable {n p b c d k v w y u x : ℤ} {g z h : ℚ}

theorem Data.represents (hi : Data n p b c d k v w y u) : IsSumOfThreeCubes n :=
  ⟨_,y,u,hi.output.symm⟩

theorem Data.square (hi : Data n p b c d k v w y u) : d^2 ∣ n-u^3 := by
  refine ⟨w*((d^2*w)^2-3*d^2*w*y+3*y^2),?_⟩
  linear_combination -hi.output

private theorem forbidden (hn : Hard n) (hc : 0 < c) (hbc : IsCoprime b c)
    (he : b^3=n*c^3) : False := by
  have h : c ∣ b := (Int.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    (by rw [he];exact dvd_mul_left _ _)
  have h₀ := Int.isUnit_iff.mp (hbc.symm.isUnit_of_dvd h)
  rw [show c=1 by omega] at he
  exact noncube hn b (by simpa using he)

theorem Data.nonzero (hn : Hard n) (hi : Data n p b c d k v w y u) :
    b^3-n*c^3 ≠ 0 ∧ 3*p*n*(b^3+n*c^3) ≠ 0 ∧ J n p b c d k v ≠ 0 := by
  have h₁ : b^3-n*c^3 ≠ 0 := fun e => forbidden hn hi.cp hi.bc (sub_eq_zero.mp e)
  have h₂ : b^3+n*c^3 ≠ 0 := fun e => forbidden hn hi.cp hi.bc.neg_left
    (by linear_combination -e)
  have hp : p ≠ 0 := by intro e;apply h₁;rw [← hi.input,e,zero_mul]
  have hn' : n ≠ 0 := by intro e;exact noncube hn 0 (by simp [e])
  have h₃ : 3*p*n*(b^3+n*c^3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hp) hn') h₂
  refine ⟨h₁,h₃,fun e => h₃ ?_⟩
  rw [← hi.weight,e,zero_mul]

theorem Data.filters (hf : Free n) (hi : Data n p b c d k v w y u) :
    d ∣ theta b c n ∧ d ∣ quad b (c*u) ∧ d^2 ∣ n-u^3 ∧ ¬3 ∣ d ∧ ¬3 ∣ c :=
  ⟨hi.denominator,hi.norm hf hi.square,hi.square,hi.d3,hi.c3⟩

theorem hit_iff (hn : Hard n) (hf : Free n) :
    (z ≠ 0 ∧ Hit n x y u g z h) ↔
      ∃ p b c d k v w : ℤ, Data n p b c d k v w y u ∧ x+y=d^2*w ∧
        g=(p:ℚ)/↑(d*c) ∧ z=(b:ℚ)/c ∧ h=↑(b*c*k)/(↑(d*c):ℚ)^2 := by
  constructor
  · rintro ⟨hz,hi⟩
    obtain ⟨p,b,c,d,a,hs,hz',hg,hh⟩ := scale_of_hit hn hz hi
    obtain ⟨k,v,w,rfl,hw,hd⟩ := hs.data hf
    have hc : (c:ℚ) ≠ 0 := by exact_mod_cast hd.cp.ne'
    have hr : (↑(d*c):ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero hd.dp.ne' hd.cp.ne'
    exact ⟨p,b,c,d,k,v,w,hd,hw,(eq_div_iff hr).mpr (by rw [mul_comm,hg]),
      (eq_div_iff hc).mpr (by rw [mul_comm,hz']),
      (eq_div_iff (pow_ne_zero 2 hr)).mpr (by rw [mul_comm,hh])⟩
  rintro ⟨p,b,c,d,k,v,w,hi,hw,rfl,rfl,rfl⟩
  rw [show x=d^2*w-y by omega]
  exact ⟨div_ne_zero (by exact_mod_cast hi.bp) (by exact_mod_cast hi.cp.ne'),hi.hit⟩

theorem image_integer_iff (hn : Hard n) (hf : Free n) (hz : z ≠ 0) :
    SecantMap.ImageAt n (x+y) (x-y) u z ↔
    ∃ p b c d k v w : ℤ, Data n p b c d k v w y u ∧ x+y=d^2*w ∧ z=(b:ℚ)/c := by
  constructor
  · rintro ⟨g,h,he,hw,hu,hl⟩
    have ho : x^3+y^3+u^3=n := by
      have hc : (x:ℚ)^3+(y:ℚ)^3+(u:ℚ)^3=n := by
        have hs := (mul_eq_zero.mp (GURotateSecant.root he hw hu hl)).resolve_left
          (mul_ne_zero (by decide : (3:ℚ) ≠ 0) (pow_ne_zero 6 hz))
        linear_combination hs/4
      exact_mod_cast hc
    obtain ⟨p,b,c,d,k,v,w,hi,hs,_,hz',_⟩ := (hit_iff hn hf).mp
      (show z ≠ 0 ∧ Hit n x y u g z h from ⟨hz,ho,he,hw,hu,hl⟩)
    exact ⟨p,b,c,d,k,v,w,hi,hs,hz'⟩
  rintro ⟨p,b,c,d,k,v,w,hi,hs,rfl⟩
  rw [show x=d^2*w-y by omega]
  exact (image_iff hi.output).mpr ⟨_,_,hi.hit⟩

#print axioms Data.represents
#print axioms Data.nonzero
#print axioms Data.filters
#print axioms hit_iff
#print axioms image_integer_iff

end Center

end ThreeCubesResearch.QC

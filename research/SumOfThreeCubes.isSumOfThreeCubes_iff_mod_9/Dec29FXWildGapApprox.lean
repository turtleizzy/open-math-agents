import Dec29FXWildGapStep

/-! The two ranges for a normalized difference of cubes. -/
namespace ThreeCubesResearch.FX.WildGap.Reduction

variable {K S : Type*} [CommRing K] [CommRing S] [IsDomain K] [IsDomain S]
  [GCDMonoid K]
variable (r : Reduction K S)
variable {a b c d u v h : K} {i l : ℕ}

omit [IsDomain S] [IsDomain K] [GCDMonoid K] in
theorem basic (eq : r.p^l*h = u*a^3-v*b^3) (ap : a = b*c+r.p^i*d) :
    r.p^l*h = (u*c^3-v)*b^3 + u*(r.p^(3*i)*d^3+
      3*r.p^i*c^2*b^2*d+3*r.p^(2*i)*c*b*d^2) := by
  rw [ap] at eq
  rw [pow_mul',pow_mul']
  linear_combination eq

theorem low (pb : r.f b ≠ 0) (uu : IsUnit u)
    (eq : r.p^l*h = u*a^3-v*b^3) (ap : a = b*c+r.p^i*d)
    (hi : 2*i ≤ r.e) (hl : 3*i < l) : r.f b ∣ r.f d := by
  have e := r.basic eq ap
  have w1 : 3*r.p^i = r.p^(3*i)*r.p^(r.e-2*i)*r.w := by
    rw [r.three,mul_right_comm,←pow_add,←pow_add,show r.e+i=3*i+(r.e-2*i) by omega]
  have w2 : 3*r.p^(2*i) = r.p^(3*i)*r.p^(r.e-i)*r.w := by
    rw [r.three,mul_right_comm,←pow_add,←pow_add,show r.e+2*i=3*i+(r.e-i) by omega]
  rw [w1,w2] at e
  let t := d^3+r.p^(r.e-2*i)*r.w*c^2*b^2*d+r.p^(r.e-i)*r.w*c*b*d^2
  have dv := r.reduce (h:=h) (y:=u*c^3-v) (z:=u*t) pb hl.le (by unfold t; linear_combination e)
  rw [r.vanish (by omega : 0 < l-3*i),zero_mul,zero_sub,map_mul] at dv
  have dt : r.f b^3 ∣ r.f t := by
    exact (uu.map r.f).dvd_mul_left.mp (dvd_neg.mp dv)
  unfold t at dt
  have ep := r.pos
  simp only [map_add,map_mul,r.vanish (by omega : 0 < r.e-i),map_pow,zero_mul,add_zero] at dt
  exact r.cube_case dt

omit [IsDomain S] in
theorem high (pb : r.f b ≠ 0)
    (eq : r.p^l*h = u*a^3-v*b^3) (ap : a = b*c+r.p^i*d)
    (hi : r.e < 2*i) (hl : r.e+i ≤ l) :
    r.f b^3 ∣ r.f (r.p^(l-(r.e+i))) * r.f h -
      r.f u * (r.f r.w * r.f c^2 * r.f b^2 * r.f d) := by
  have e := r.basic eq ap
  have w1 : 3*r.p^i = r.p^(r.e+i)*r.w := by
    rw [r.three,mul_right_comm,pow_add]
  have w2 : 3*r.p^(2*i) = r.p^(r.e+i)*r.p^i*r.w := by
    rw [r.three,mul_right_comm,←pow_add,←pow_add,show r.e+2*i=r.e+i+i by omega]
  have w3 : r.p^(3*i) = r.p^(r.e+i)*r.p^(2*i-r.e) := by
    rw [←pow_add,show 3*i=r.e+i+(2*i-r.e) by omega]
  rw [w1,w2,w3] at e
  let t := r.p^(2*i-r.e)*d^3+r.w*c^2*b^2*d+r.p^i*r.w*c*b*d^2
  have dv := r.reduce (h:=h) (y:=u*c^3-v) (z:=u*t) pb hl (by unfold t; linear_combination e)
  unfold t at dv
  simp only [map_add,map_mul,r.vanish (by omega : 0 < 2*i-r.e),
    r.vanish (by omega : 0 < i),map_pow,zero_mul,zero_add,add_zero] at dv
  rw [map_pow]
  exact dv

#print axioms low
#print axioms high
end ThreeCubesResearch.FX.WildGap.Reduction

import Dec30NXUMordell

/-! Rational triples with arbitrary powers of three dividing the third denominator. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Tangent

variable {c a b l m u : ℤ}

theorem Point.raise (p : Point c a b l) (j : ℕ) :
    ∃ x y z : ℤ, Point c x y z ∧ 3^(j+1)∣z := by
  induction j with
  | zero => exact ⟨_,_,_,p,by simpa using p.three⟩
  | succ j ih =>
    obtain ⟨x,y,z,q,k⟩ := ih
    refine ⟨_,_,_,q.step,?_⟩
    rw [pow_succ' _ (j+1)]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ k) _

theorem Point.triple (p : Point (c6 u) a b l) (h : u≠0) :
    ∃ x y z : ℚ, x^3+y^3+z^3=target u ∧ x+y=u ∧ 4*(u:ℚ)*l^2*z= -3*a := by
  have hu : (u:ℚ)≠0 := by exact_mod_cast h
  have hl : (l:ℚ)≠0 := by exact_mod_cast p.den
  let t := ((b:ℚ)/(4*u^2*l^3)-u)/2
  let d := (a:ℚ)/(4*u*l^2)
  have q := congrArg (Int.cast (R:=ℚ)) p.eq
  unfold c6 at q
  push_cast at q
  have e : F (u:ℚ) t d=0 := by
    have i : (a:ℚ)=4*u*l^2*d := by unfold d;field_simp
    have j : (b:ℚ)=4*u^2*l^3*(2*t+u) := by unfold t;field_simp;ring
    rw [i,j] at q
    apply mul_left_cancel₀ (show (64:ℚ)*u^3*l^6≠0 by positivity)
    rw [mul_zero]
    unfold F
    linear_combination -q
  refine ⟨3*t+2*u,-3*t-u,-3*d,?_,by ring,?_⟩
  · unfold target
    push_cast
    exact sub_eq_zero.mp ((transfer (u:ℚ) t d).trans (by rw [e,mul_zero]))
  unfold d
  field_simp

theorem denom {z : ℚ} {k : ℕ} (p : ¬3∣a) (h : (3:ℤ)^(k+1)∣l)
    (e : 4*(u:ℚ)*l^2*z= -3*a) : 3^k∣z.den := by
  have t : (4*u*l^2*z.num:ℤ)= -3*a*z.den := by
    have f := congrArg (fun q : ℚ => q*z.den) e
    rw [mul_assoc _ z,Rat.mul_den_eq_num] at f
    exact_mod_cast f
  obtain ⟨m,q⟩ := h
  rw [pow_succ] at q
  have d : (3:ℤ)^k∣a*z.den := by
    refine ⟨-4*u*l*m*z.num,?_⟩
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
    linear_combination t-4*u*l*z.num*q
  have v := ((Int.prime_three.coprime_iff_not_dvd.mpr p).pow_left
    (m:=k)).dvd_of_dvd_mul_left d
  exact_mod_cast v

theorem tower (i : ¬3∣u) (q : (u-m^3)^2=4) (t : m≠0) (z : 3∣m) (k : ℕ) :
    ∃ x y r : ℚ, x^3+y^3+r^3=target u ∧ x+y=u ∧ 3^k∣r.den := by
  obtain ⟨a,b,l,p,h⟩ := (start_curve i q t z).raise k
  obtain ⟨x,y,r,e,j,f⟩ := p.triple (by omega)
  exact ⟨x,y,r,e,j,denom p.unit h f⟩

#check tower
#print axioms tower
end Tangent

end ThreeCubesResearch.NX

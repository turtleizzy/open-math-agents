import PrimeTwistDensity
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! A representation with one integral coordinate and an inert prime
denominator forces an explicit lower bound on the size of that coordinate,
unless the prime can be removed. -/
namespace ThreeCubesResearch.InertCoordinate

open SumOfThreeCubes

theorem pair_divisible {p : ℕ} (hp : p.Prime) (hp3 : p%3=2) {x y : ℤ}
    (hx : ¬(p:ℤ)∣x) (h : (p:ℤ)^3 ∣ x^3+y^3) : (p:ℤ)^3 ∣ x+y := by
  let : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h₀ : ((x:ZMod (p^3))^3+(y:ZMod (p^3))^3)=0 := by
    have d : ((p^3:ℕ):ℤ)∣x^3+y^3 := by exact_mod_cast h
    simpa only [Int.cast_add,Int.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^3)).2 d
  have modp : IsUnit (x:ZMod (p^3)) := by
    have hc : IsCoprime ((p:ℤ)^3) x := ((Int.prime_iff_natAbs_prime.2 (by simpa using hp)).coprime_iff_not_dvd.2 hx).pow_left
    apply (ZMod.coe_int_isUnit_iff_isCoprime x (p^3)).2
    exact_mod_cast hc
  have unique := PrimeTwistDensity.unit_cube_unique hp hp3 2 (modp.pow 3)
  have eqn := unique.unique (show (x:ZMod (p^3))^3=(x:ZMod (p^3))^3 from rfl)
    (show (-(y:ZMod (p^3)))^3=(x:ZMod (p^3))^3 by linear_combination -h₀)
  have zero : ((x+y:ℤ):ZMod (p^3))=0 := by push_cast; linear_combination eqn
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^3)).1 zero

private theorem cube_sum_bound (x y : ℤ) : |x+y|^3≤4*|x^3+y^3| := by
  have eqn : 4*(x^3+y^3)=(x+y)*((x+y)^2+3*(x-y)^2) := by ring
  have e := congrArg abs eqn
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤(x+y)^2+3*(x-y)^2 by positivity)] at e
  calc
    |x+y|^3 = |x+y| *(x+y)^2 := by rw [← sq_abs (x+y)]; ring
    _ ≤ |x+y| *((x+y)^2+3*(x-y)^2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x-y)]) (abs_nonneg _)
    _ = 4*|x^3+y^3| := by simpa using e.symm

theorem height_or_integral {p : ℕ} (hp : p.Prime) (hp3 : p%3=2) {n w x y : ℤ}
    (h : x^3+y^3+(p*w)^3=n*(p:ℤ)^3) :
    IsSumOfThreeCubes n ∨ (p:ℤ)^6≤4*|n-w^3| := by
  have pn : (0:ℤ)<p := by exact_mod_cast hp.pos
  have pz : (p:ℤ)≠0 := pn.ne'
  have eqn : x^3+y^3=(n-w^3)*(p:ℤ)^3 := by linear_combination h
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  by_cases hx : (p:ℤ)∣x
  · obtain ⟨a,ha⟩ := hx
    have hdv : (p:ℤ)∣y^3 := ⟨(n-w^3)*(p:ℤ)^2-(p:ℤ)^2*a^3,by rw [ha] at eqn; linear_combination eqn⟩
    obtain ⟨b,hb⟩ := pp.dvd_of_dvd_pow hdv
    refine .inl ⟨a,b,w,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 3 pz); rw [ha,hb] at h; linear_combination -h
  by_cases zero : x+y=0
  · left
    have e : n=w^3 := by
      apply mul_left_cancel₀ (pow_ne_zero 3 pz)
      rw [show x= -y by omega] at h; linear_combination -h
    exact ⟨0,0,w,by simpa using e⟩
  right
  obtain ⟨t,ht⟩ := pair_divisible hp hp3 hx ⟨n-w^3,eqn.trans (mul_comm _ _)⟩
  have tn : t≠0 := fun z => zero (by simpa [z] using ht)
  have pos : 1≤|t| := by
    rcases le_or_gt 0 t with e|e
    · rw [abs_of_nonneg e]; omega
    · rw [abs_of_neg e]; omega
  have p3 : (0:ℤ)<(p:ℤ)^3 := by positivity
  have low : (p:ℤ)^3≤|x+y| := by rw [ht,abs_mul,abs_of_pos p3]; simpa using mul_le_mul_of_nonneg_left pos p3.le
  have bound := le_trans (pow_le_pow_left₀ p3.le low 3) (cube_sum_bound x y)
  rw [eqn,abs_mul,abs_of_pos p3] at bound
  apply le_of_mul_le_mul_right (a:=(p:ℤ)^3) (b:=(p:ℤ)^6) (c:=4*|n-w^3|) _ p3
  linear_combination bound

end ThreeCubesResearch.InertCoordinate

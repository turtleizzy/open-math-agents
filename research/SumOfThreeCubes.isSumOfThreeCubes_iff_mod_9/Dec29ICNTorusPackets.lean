import Mathlib

/-! On translating a nonzero pole of the first transverse ratio, a second
Newton break would force the integral transverse gap to exceed three. -/
namespace ThreeCubesResearch.ICN.Torus
open Polynomial

theorem packet_limit {b d p l m j s : ℤ}
    (bp : 0<b) (bn : ¬(3:ℤ)∣b) (dp : 0<d) (sp : 0<s)
    (crit : p<s*d) (start : b*p=3*d*l)
    (left : 0≤ m) (strict : m < l) (stop : b*j=(b-3*d)*m)
    (wa : s∣l-m) (wb : s∣l-p-j) :
    ∃ k v : ℤ, 0<k ∧ 3∣k ∧ k<d ∧ b*k=3*d*v ∧ s*v=l-m := by
  obtain ⟨v,hv⟩:=wa
  obtain ⟨u,hu⟩:=wb
  have eq : s*(v-u)=p-(m-j) := by linear_combination hu-hv
  have rel : b*(v-u)=3*d*v := by
    apply mul_left_cancel₀ sp.ne'
    linear_combination b*eq + start + stop + 3*d*hv
  have vp : 0<v := pos_of_mul_pos_right (hv ▸ sub_pos.mpr strict) sp.le
  have kp : 0<v-u := pos_of_mul_pos_right (rel.symm ▸ (by positivity : 0<3*d*v)) bp.le
  have kd : 3∣v-u :=
    (Int.prime_three.dvd_or_dvd (show 3∣b*(v-u) by rw [rel];exact ⟨d*v,by ring⟩)).resolve_left bn
  have mn : 0≤ m-j := by
    apply nonneg_of_mul_nonneg_right _ bp
    have s0 : 0≤3*d*m := by positivity
    linear_combination s0+stop
  have lt : v-u<d := by
    apply lt_of_mul_lt_mul_left _ sp.le
    omega
  exact ⟨v-u,v,kp,kd,lt,rel,hv.symm⟩

theorem small_gap {b d p l m j s : ℤ}
    (bp : 0<b) (bn : ¬(3:ℤ)∣b) (dp : 0<d) (ds : d≤3) (sp : 0<s)
    (crit : p<s*d) (start : b*p=3*d*l)
    (left : 0≤ m) (strict : m < l) (stop : b*j=(b-3*d)*m)
    (wa : s∣l-m) (wb : s∣l-p-j) : False := by
  obtain ⟨_,_,_,_,_,_⟩:=packet_limit bp bn dp sp crit start left strict stop wa wb
  omega

section Polynomial
variable {K : Type*} [Field K] [CharZero K]

private theorem deriv (A : K[X]) (m : ℕ) :
    X*derivative (X^m*A)=X^m*((m:K[X])*A+X*derivative A) := by
  cases m with
  | zero => simp
  | succ n =>
    rw [derivative_mul,derivative_pow,derivative_X,Nat.succ_sub_one,map_natCast,pow_succ]
    ring

/-- Comparing the lowest coefficients in the homogeneous differential equation. -/
theorem translated_orders {A B : K[X]} {m j : ℕ} {b d : ℤ}
    (a0 : eval 0 A≠0) (b0 : eval 0 B≠0)
    (h : (b:K[X])*(X^m*A)*(X*derivative (X^j*B))=
      ((b:K[X])-3*(d:K[X]))*(X^j*B)*(X*derivative (X^m*A))) :
    b*j=(b-3*d)*m := by
  rw [deriv,deriv] at h
  have e : (b:K[X])*A*((j:K[X])*B+X*derivative B)=
      ((b:K[X])-3*(d:K[X]))*B*((m:K[X])*A+X*derivative A) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero m X_ne_zero) (pow_ne_zero j X_ne_zero))
    linear_combination h
  have c:=congrArg (eval 0) e
  simp only [eval_mul,eval_add,eval_X,zero_mul,add_zero,eval_sub,
    eval_intCast,eval_natCast,eval_ofNat] at c
  apply Int.cast_injective (α:=K)
  push_cast
  apply mul_left_cancel₀ (mul_ne_zero a0 b0)
  linear_combination c

omit [CharZero K] in
/-- At the first critical radius all three translated polynomials have zero
constant term, which prevents a nonzero level. -/
theorem critical {x y z : K[X]} {u : K} (ux : eval 0 x=0) (uy : eval 0 y=0)
    (uz : eval 0 z=0) (level : x^3+y^3+z^3=C u) : u=0 := by
  have e:=congrArg (eval 0) level
  simpa [ux,uy,uz] using e.symm

end Polynomial

#print axioms packet_limit
#print axioms small_gap
#print axioms translated_orders
#print axioms critical
end ThreeCubesResearch.ICN.Torus

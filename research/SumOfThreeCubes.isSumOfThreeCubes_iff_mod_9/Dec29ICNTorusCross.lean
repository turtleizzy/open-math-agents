import Mathlib

/-! Two equal-order poles on a varying cubic. The polynomial vectors in this file
have been multiplied by X^m to clear the Laurent denominators. -/
namespace ThreeCubesResearch.ICN.Torus
open Polynomial

variable {K : Type*} [Field K]

private theorem coeff_mul_zero (u v : K[X]) : (u*v).coeff 0=u.coeff 0*v.coeff 0 := by
  simp [coeff_zero_eq_eval_zero]

private theorem strip {p q f : K[X]} {n : ℕ} (p0 : p.coeff 0 ≠ 0)
    (h : p*q=X^n*f) : X^n ∣ q := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc] at h
    have h0 := congrArg (fun r : K[X] => r.coeff 0) h
    simp only [coeff_mul_zero,coeff_X_zero,zero_mul] at h0
    obtain ⟨q',rfl⟩:=X_dvd_iff.mpr ((mul_eq_zero.mp h0).resolve_left p0)
    rw [mul_left_comm p X q'] at h
    rw [pow_succ']
    exact mul_dvd_mul_left X (ih (mul_left_cancel₀ X_ne_zero h))

private theorem vanish {p q f : K[X]} {m : ℕ} (p0 : p.coeff 0 ≠ 0)
    (pd : p.natDegree=2*m) (f0 : f.coeff 0 = 0) (fd : f.natDegree ≤ 4*m)
    (h : p^2*q=X^(3*m)*f) : q=0 := by
  by_contra hq
  have hp : p≠0 := fun e => p0 (by simp [e])
  have hf : f≠0 := fun e => mul_ne_zero (pow_ne_zero 2 hp) hq (h.trans (by simp [e]))
  have order := congrArg natDegree h
  rw [natDegree_mul (pow_ne_zero 2 hp) hq,natDegree_pow,pd,
    natDegree_mul (pow_ne_zero _ X_ne_zero) hf,natDegree_X_pow] at order
  obtain ⟨g,hg⟩:=X_dvd_iff.mpr f0
  have hp0 : (p^2).coeff 0≠0 := by
    rw [sq,coeff_mul_zero]
    exact mul_ne_zero p0 p0
  have ht : p^2*q=X^(3*m+1)*g := by rw [h,hg,pow_succ,mul_assoc]
  have hc:=natDegree_le_of_dvd (strip hp0 ht) hq
  rw [natDegree_X_pow] at hc
  omega

private theorem adj {x y z a b c d e f r : K[X]}
    (level : x^3+y^3+z^3=r)
    (t₁ : x^2*a+y^2*b+z^2*c=0)
    (t₂ : x^2*d+y^2*e+z^2*f=0) :
    x^2*(x*(b*f-c*e)+y*(c*d-a*f)+z*(a*e-b*d))=r*(b*f-c*e) := by
  linear_combination (b*f-c*e)*level - (y*f-z*e)*t₁ - (z*b-y*c)*t₂

/-- If the endpoint at zero has constant projective coordinates, the leading
terms of the two derivative vectors are parallel. The Laurent degrees then force
all minors to vanish identically. -/
theorem rank_one {x y z a b c d e f : K[X]} {m : ℕ}
    (level : x^3+y^3+z^3=X^(3*m))
    (t₁ : x^2*a+y^2*b+z^2*c=0)
    (t₂ : x^2*d+y^2*e+z^2*f=0)
    (x0 : x.coeff 0≠0) (xd : x.natDegree=2*m)
    (bd : b.natDegree≤2*m) (cd : c.natDegree≤2*m)
    (ed : e.natDegree≤2*m) (fd : f.natDegree≤2*m)
    (leading : b.coeff 0 * f.coeff 0 = c.coeff 0 * e.coeff 0) :
    b*f-c*e=0 ∧ c*d-a*f=0 ∧ a*e-b*d=0 := by
  have gd : (b*f-c*e).natDegree≤4*m := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by omega)
  have g0 : (b*f-c*e).coeff 0=0 := by
    rw [coeff_sub,coeff_mul_zero,coeff_mul_zero,leading,sub_self]
  have h₁:=adj level t₁ t₂
  have hr:=vanish x0 xd g0 gd h₁
  have h₂:=adj (r:=X^(3*m)) (x:=y) (y:=z) (z:=x) (a:=b) (b:=c) (c:=a) (d:=e) (e:=f) (f:=d)
    (by linear_combination level) (by linear_combination t₁) (by linear_combination t₂)
  have h₃:=adj (r:=X^(3*m)) (x:=z) (y:=x) (z:=y) (a:=c) (b:=a) (c:=b) (d:=f) (e:=d) (f:=e)
    (by linear_combination level) (by linear_combination t₁) (by linear_combination t₂)
  have red (p : K[X]) (h : X^(3*m)*p=0) : p=0 :=
    (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ X_ne_zero)
  exact ⟨red _ (by linear_combination x^2*hr-h₁),
    red _ (by linear_combination y^2*hr-h₂),red _ (by linear_combination z^2*hr-h₃)⟩

/-- A nontrivial scalar of order three cannot act on a Laurent parametrization
with equal pole orders by scaling its parameter. Different coordinates may
realize the two maximal orders. -/
theorem scalar_impossible {ω μ : K} {j : ℕ} {p q : K[X]}
    (ord : ω^3=1) (prim : ω≠1) (low : p.coeff 0 ≠ 0) (high : q.coeff (2*j) ≠ 0)
    (a : p.comp (C μ*X)=C (ω*μ^j)*p)
    (b : q.comp (C μ*X)=C (ω*μ^j)*q) : False := by
  have s:=congrArg (fun r : K[X] => r.coeff 0) a
  have t:=congrArg (fun r : K[X] => r.coeff (2*j)) b
  simp only [comp_C_mul_X_coeff,coeff_C_mul,pow_zero,mul_one] at s t
  have u : ω*μ^j=1 := mul_right_cancel₀ low (by rw [←s,one_mul])
  have v : (μ^j)^2=1 := by
    rw [u,one_mul,mul_comm 2 j,pow_mul,mul_comm j 2] at t
    exact mul_left_cancel₀ high (by rw [t,mul_one])
  have w : ω^2=1 := by
    calc
      ω^2=ω^2*(μ^j)^2 := by rw [v,mul_one]
      _=1 := by rw [←mul_pow,u,one_pow]
  apply prim
  linear_combination ord - ω*w

#print axioms rank_one
#print axioms scalar_impossible
end ThreeCubesResearch.ICN.Torus

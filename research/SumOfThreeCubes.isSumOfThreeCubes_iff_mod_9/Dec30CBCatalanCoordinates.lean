import Dec30NXTorSquare

/-! Exact coordinates, a quadratic norm, and the elementary gap bound. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Catalan

open NX.Toric
open scoped Classical

set_option maxHeartbeats 2500000

section Chart

variable {n x y z k m p q g : ℤ}

structure Chart (n x y z k m p q g : ℤ) : Prop where
  level : x^3+y^3+z^3=n
  x0 : x≠0
  y0 : y≠0
  z0 : z≠0
  k0 : k≠0
  mp : 0< m
  qp : 0<q
  slope : k*(y*z)=m*x^2
  reduced : IsCoprime k m
  px : x= -g*p
  qy : y=g*q
  red : IsCoprime p q

theorem fraction {a b : ℤ} (h : b≠0) :
    ∃ p q : ℤ, 0<q ∧ p*b=q*a ∧ IsCoprime p q := by
  let r := (a:ℚ)/(b:ℚ)
  have l := r.num_div_den
  change (r.num:ℚ)/r.den=(a:ℚ)/b at l
  have q0 : (0:ℚ)< r.den := by exact_mod_cast r.den_pos
  have e := (div_eq_div_iff q0.ne' (by exact_mod_cast h : (b:ℚ)≠0)).mp l
  rw [mul_comm (a:ℚ)] at e
  exact ⟨r.num,r.den,by exact_mod_cast r.den_pos,by exact_mod_cast e,
    Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast];exact r.reduced)⟩

theorem chart (l : x^3+y^3+z^3=n) (v : x≠0) (i : y≠0) (j : z≠0) :
    ∃ k m p q g, Chart n x y z k m p q g := by
  obtain ⟨k,m,t,b,w⟩ := fraction (a:=x^2) (mul_ne_zero i j)
  obtain ⟨p,q,d,f,r⟩ := fraction (a:= -x) i
  have h : k≠0 := by
    intro e
    rw [e,zero_mul] at b
    exact mul_ne_zero t.ne' (pow_ne_zero _ v) b.symm
  obtain ⟨g,e⟩ := r.symm.dvd_of_dvd_mul_left (show q∣p*y from ⟨-x,f⟩)
  exact ⟨k,m,p,q,g,l,v,i,j,h,t,d,b,w,by
    apply mul_left_cancel₀ d.ne'
    rw [e] at f
    linear_combination f,e.trans (mul_comm _ _),r⟩

namespace Chart

theorem cut (s : Chart n x y z k m p q g) : k*q*z=m*g*p^2 := by
  have h := s.slope
  rw [s.px,s.qy] at h
  have g0 : g≠0 := left_ne_zero_of_mul (s.qy ▸ s.y0 : g*q≠0)
  apply mul_left_cancel₀ g0
  linear_combination h

theorem denominator (s : Chart n x y z k m p q g) : q^2≤ m*|y| := by
  have i := s.red.symm.pow_right (n:=2)
  have h : q∣m*g := i.dvd_of_dvd_mul_right ⟨k*z,by linear_combination -s.cut⟩
  have e : q^2∣m*y := by
    obtain ⟨u,j⟩ := h
    exact ⟨u,by rw [s.qy,←mul_assoc,j];ring⟩
  have m0 := s.mp
  have z : q^2∣|m*y| := by
    obtain ⟨r,h⟩ := e
    exact ⟨|r|,by rw [h,abs_mul,abs_of_nonneg (sq_nonneg q)]⟩
  have t := Int.le_of_dvd (show 0< |m*y| from abs_pos.mpr (mul_ne_zero m0.ne' s.y0)) z
  rwa [abs_mul,abs_of_pos m0] at t

theorem exact_form (s : Chart n x y z k m p q g) :
    k^3*q^6*n=y^3*(k^3*(q^6-p^3*q^3)+m^3*p^6) := by
  have r := congrArg (fun a : ℤ => a^3) s.cut
  rw [←s.level,s.px,s.qy]
  linear_combination q^3*r

theorem level_lower (s : Chart n x y z k m p q g) (v : n≠0) :
    |y|^3≤ |k|^3*q^6*|n| := by
  have a := s.k0
  have b := s.qp
  have f : y^3∣k^3*q^6*n := ⟨_,s.exact_form⟩
  have e : |y^3|∣|k^3*q^6*n| := by
    obtain ⟨r,h⟩ := f
    exact ⟨|r|,by rw [h,abs_mul]⟩
  have l := Int.le_of_dvd (abs_pos.mpr (by positivity : k^3*q^6*n≠0)) e
  rwa [abs_mul,abs_mul,abs_pow,abs_pow,abs_pow,abs_of_pos b] at l

theorem real_form (s : Chart n x y z k m p q g) :
    (n:ℝ)/(y:ℝ)^3=1-((p:ℝ)/q)^3+((m:ℝ)/k)^3*((p:ℝ)/q)^6 := by
  have k0 : (k:ℝ)≠0 := by exact_mod_cast s.k0
  have y0 : (y:ℝ)≠0 := by exact_mod_cast s.y0
  have q0 : (q:ℝ)≠0 := by exact_mod_cast s.qp.ne'
  have h := congrArg (Int.cast (R:=ℝ)) s.exact_form
  push_cast at h
  field_simp
  linear_combination h

#print axioms chart
#print axioms denominator
#print axioms level_lower
#print axioms real_form
end Chart

end Chart

section Norm

open Polynomial

structure Quad (m k : ℤ) (a b : ℝ) : Prop where
  kn : k≠0
  mn : m≠0
  sum : a+b=1
  prod : (k:ℝ)^3*a*b=(m:ℝ)^3

namespace Quad

variable {k m : ℤ} {a b : ℝ}

theorem irrational (s : Quad m k a b) : Irrational a := by
  rintro ⟨x,h⟩
  apply nonsquare_rat (t:=(m:ℚ)/k) (y:=1-2*x)
    (div_ne_zero (by exact_mod_cast s.mn) (by exact_mod_cast s.kn))
  apply Rat.cast_injective (α:=ℝ)
  push_cast
  have q : (k:ℝ)≠0 := by exact_mod_cast s.kn
  rw [h]
  field_simp
  linear_combination 4*a*(k:ℝ)^3*s.sum-4*s.prod

theorem encode (s : Quad m k a b) (P : ℤ[X]) {j : ℕ} (h : P.natDegree≤j) :
    ∃ U V W : ℤ, (k:ℝ)^(3*j)*aeval a P=U+V*a ∧
      (k:ℝ)^(3*j)*aeval b P=U+V*b ∧
      (k:ℝ)^(3*j)*aeval a P*aeval b P=W := by
  induction P using Polynomial.recOnHorner generalizing j with
  | M0 => exact ⟨0,0,0,by simp⟩
  | MC P t _ _ ih =>
    rw [natDegree_add_C] at h
    obtain ⟨U,V,W,u,v,w⟩ := ih h
    refine ⟨U+k^(3*j)*t,V,W+t*(2*U+V)+k^(3*j)*t^2,?_,?_,?_⟩
    · simp only [map_add,aeval_C,algebraMap_int_eq]
      push_cast
      linear_combination u
    · simp only [map_add,aeval_C,algebraMap_int_eq]
      push_cast
      linear_combination v
    simp only [map_add,aeval_C,algebraMap_int_eq]
    push_cast
    linear_combination w+(t:ℝ)*(u+v)+(t:ℝ)*V*s.sum
  | MX P i ih =>
    rw [natDegree_mul_X i] at h
    cases j with
    | zero => omega
    | succ l =>
      obtain ⟨U,V,W,u,v,w⟩ := ih (by omega : P.natDegree≤l)
      refine ⟨-m^3*V,k^3*(U+V),m^3*W,?_,?_,?_⟩
      · rw [show 3*(l+1)=3*l+3 by omega,pow_add,map_mul,aeval_X]
        push_cast
        linear_combination (k:ℝ)^3*a*u+(k:ℝ)^3*a*V*s.sum-(V:ℝ)*s.prod
      · rw [show 3*(l+1)=3*l+3 by omega,pow_add,map_mul,aeval_X]
        push_cast
        linear_combination (k:ℝ)^3*b*v+(k:ℝ)^3*b*V*s.sum-(V:ℝ)*s.prod
      rw [show 3*(l+1)=3*l+3 by omega,pow_add,map_mul,map_mul,aeval_X,aeval_X]
      push_cast
      linear_combination (k:ℝ)^3*a*b*w+(W:ℝ)*s.prod

theorem norm (s : Quad m k a b) {P : ℤ[X]} {j : ℕ} (h : P.natDegree≤j)
    (v : aeval b P≠0) :
    1≤ |(k:ℝ)|^ (3*j)*|aeval a P| *|aeval b P| := by
  obtain ⟨U,V,W,e,f,g⟩ := s.encode P h
  have k0 : (k:ℝ)≠0 := by exact_mod_cast s.kn
  have i : aeval a P≠0 := by
    intro z
    rw [z,mul_zero] at e
    by_cases l : (V:ℝ)=0
    · have u0 : (U:ℝ)=0 := by simpa [l] using e.symm
      rw [l,u0,zero_mul,add_zero] at f
      exact mul_ne_zero (pow_ne_zero _ k0) v f
    exact s.irrational.ne_rational (-U) V (by
      rw [Int.cast_neg,eq_div_iff l]
      linear_combination -e)
  have t : W≠0 := by
    intro w
    rw [w,Int.cast_zero] at g
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ k0) i) v g
  rw [←abs_pow,←abs_mul,←abs_mul,g,←Int.cast_abs]
  exact_mod_cast (Int.one_le_abs t)

#print axioms irrational
#print axioms encode
#print axioms norm
end Quad

end Norm

section Gap

open Polynomial

variable {k m p q : ℤ} {a b C E F : ℝ} {P Q P' Q' : ℤ[X]} {j : ℕ}

def err (p q : ℤ) (P Q : ℤ[X]) := Polynomial.C q * P - Polynomial.C p * Q

theorem err_eval (p q : ℤ) (P Q : ℤ[X]) (x : ℝ) :
    aeval x (err p q P Q)=q*aeval x P-p*aeval x Q := by simp [err]

theorem err_deg (p q : ℤ) (i : P.natDegree≤j) (l : Q.natDegree≤j) :
    (err p q P Q).natDegree≤j := by
  apply le_trans (natDegree_sub_le _ _)
  exact max_le (natDegree_C_mul_le _ _ |>.trans i) (natDegree_C_mul_le _ _ |>.trans l)

theorem err_one (p q : ℤ) (v : 0<q)
    (e : aeval b P*aeval b Q'≠aeval b P'*aeval b Q) :
    aeval b (err p q P Q)≠0 ∨ aeval b (err p q P' Q')≠0 := by
  by_contra! h
  obtain ⟨r,s⟩ := h
  rw [err_eval] at r s
  apply e
  apply mul_left_cancel₀ (by positivity : (q:ℝ)≠0)
  linear_combination aeval b Q'*r-aeval b Q*s

theorem err_first (h : 0<q) (i : |p|≤2*q)
    (v : |aeval a P| +2*|aeval a Q|≤ C) :
    |aeval a (err p q P Q)|≤ q*C := by
  have f : |(p:ℝ)|≤ 2*(q:ℝ) := by exact_mod_cast i
  rw [err_eval]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0<(q:ℝ))]
  have g := mul_le_mul_of_nonneg_left v (by positivity : 0≤(q:ℝ))
  linarith only [g,mul_le_mul_of_nonneg_right f (abs_nonneg (aeval a Q))]

theorem err_second (h : 0<q) (v : |aeval b Q|≤ C)
    (e : |aeval b P-aeval b Q*F|≤ E) :
    |aeval b (err p q P Q)|≤ q*(E+C*|(p:ℝ)/q-F|) := by
  have q0 : 0<(q:ℝ) := by positivity
  rw [err_eval,show (q:ℝ)*aeval b P-p*aeval b Q=
    (q:ℝ)*((aeval b P-aeval b Q*F)-aeval b Q*((p:ℝ)/q-F)) by field_simp;ring,
    abs_mul,abs_of_pos q0]
  apply mul_le_mul_of_nonneg_left _ q0.le
  apply le_trans (abs_sub _ _)
  rw [abs_mul]
  exact add_le_add e (mul_le_mul_of_nonneg_right v (abs_nonneg _))

theorem Quad.gap (s : Quad m k a b) (h : 0<q) (i : |p|≤2*q)
    (l : P.natDegree≤j) (r : Q.natDegree≤j) (g : aeval b (err p q P Q)≠0)
    (u : |aeval a P| +2*|aeval a Q|≤ C) (v : |aeval b Q|≤ C)
    (e : |aeval b P-aeval b Q*F|≤ E)
    (t : 2*|(k:ℝ)|^(3*j)*(q:ℝ)^2*C*E≤1) :
    1≤ 2*|(k:ℝ)|^(3*j)*(q:ℝ)^2*C^2*|(p:ℝ)/q-F| := by
  have c : 0≤ C := (abs_nonneg _).trans v
  have z := (s.norm (err_deg p q l r) g).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (err_first h i u) (by positivity))
      (err_second h v e) (abs_nonneg _) (by positivity))
  linarith only [z,t]

#print axioms err_one
#print axioms Quad.gap

end Gap

end ThreeCubesResearch.Bridge.Catalan
end

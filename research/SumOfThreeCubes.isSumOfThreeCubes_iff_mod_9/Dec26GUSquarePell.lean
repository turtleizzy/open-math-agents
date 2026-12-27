import Dec26GUSquareSplit

/-! A family on the mixed branch with a quadratic equation
and one congruence for its input variables. -/
namespace ThreeCubesResearch.GUSquare

variable {s p u q A m f g j l a b : ℤ}

theorem Split.realized (h : Split f g p q u j l a b) (eq : f*g=3*s)
    (ne : s*(p*q)≠0) :
    ∃ n v : ℤ, value s (4*n-s^3) u v (p*q)=1 ∧
      64*u^6*(4*n-s^3)=3*s*((j*l)^2+6*(p*q)*(j*l)-3*(p*q)^2)+
        4*(f^2*p^3*j-g^2*q^3*l) ∧
      ∃ x y z : ℤ, x+y=s ∧ n=x^3+y^3+z^3 ∧ IsCoprime (s^3-4*n) (2*z) := by
  obtain ⟨d,v,e,hp,_,ht,hv⟩ := h.chart eq
  have odd₁ : ¬(2:ℤ)∣s := by
    rintro ⟨r,hr⟩
    rw [hr] at e
    have z : (2:ℤ)∣1 :=
      ⟨(f*p^2*a-u)*(a*b)+3*r*(p*q)*d,by linear_combination -e⟩
    norm_num at z
  have odd₂ : ¬(2:ℤ)∣d := by
    rintro ⟨r,hr⟩
    rw [hr] at e
    have z : (2:ℤ)∣1 :=
      ⟨(f*p^2*a-u)*(a*b)+3*s*(p*q)*r,by linear_combination -e⟩
    norm_num at z
  obtain ⟨x,hx⟩ : (2:ℤ)∣s+d := by omega
  let n := x^3+(s-x)^3+(a*b)^3
  have en : 4*n-s^3=4*(a*b)^3+3*s*d^2 := by
    unfold n
    rw [show d=2*x-s by omega]
    ring
  rw [←en] at hv
  exact ⟨n,v,hv,en ▸ h.level eq ne hp ht,GUSquare.sound hv⟩

structure Pell (s p u A m : ℤ) : Prop where
  nz : u≠0
  cop : IsCoprime (3*s*p) (2*u)
  norm : u^2+3*m^2=A*p^3*s^2
  res : 4*u^2∣3*s*p^2+3*m-u

namespace Pell

theorem split (h : Pell s p u A m) :
    ∃ a b : ℤ, Split (3*s) 1 p (3*m-u) u (A*(u-m)) 1 a b := by
  have main : (3*s)^2*p^3*(A*(u-m))+1^2*(3*m-u)^3*1=8*u^3 := by
    linear_combination -9*(u-m)*h.norm
  have c : IsCoprime (3*s*p) (1*(3*m-u)) := by
    obtain ⟨r,t,e⟩ := h.cop.pow_right (n:=3)
    exact ⟨r+t*(3*s)*p^2*A*(u-m),t*(3*m-u)^2,by linear_combination e+t*main⟩
  obtain ⟨b,hb⟩ := h.res
  have cc : IsCoprime (4*u^2) (3*s*p^2) := by
    rw [show 4*u^2=(2*u)^2 by ring]
    exact (h.cop.symm.of_mul_right_left.mul_right
      h.cop.symm.of_mul_right_right.pow_right).pow_left
  have ha : 4*u^2∣3*s*p*(A*(u-m))-1*(3*m-u)^2 := by
    apply cc.dvd_of_dvd_mul_left
    exact ⟨2*u-(3*m-u)^2*b,by linear_combination main-(3*m-u)^2*hb⟩
  obtain ⟨a,ha⟩ := ha
  exact ⟨a,b,c,h.nz,main,ha.symm,by linear_combination -hb⟩

theorem produce (h : Pell s p u A m) :
    ∃ n v : ℤ, value s (4*n-s^3) u v (p*(3*m-u))=1 ∧
      64*u^6*(4*n-s^3)=
        3*s*((A*(u-m))^2+6*p*(3*m-u)*(A*(u-m))-3*(p*(3*m-u))^2)+
        4*((3*s)^2*p^3*(A*(u-m))-(3*m-u)^3) ∧
      ∃ x y z : ℤ, x+y=s ∧ n=x^3+y^3+z^3 ∧ IsCoprime (s^3-4*n) (2*z) := by
  obtain ⟨a,b,g⟩ := h.split
  have nz := h.nz
  have ne : s*p≠0 := by
    intro e
    have e₁ : 3*s*p=0 := by linear_combination 3*e
    have cc := h.cop
    rw [e₁] at cc
    obtain ⟨r,t,ht⟩ := cc
    have z : (2:ℤ)∣1 := ⟨t*u,by linear_combination -ht⟩
    norm_num at z
  have ns : s≠0 := left_ne_zero_of_mul ne
  have np : p≠0 := right_ne_zero_of_mul ne
  have nq : 3*m-u≠0 := by
    intro e
    obtain ⟨r,t,ht⟩ := g.cop
    rw [e] at ht
    have z : (3:ℤ)∣1 := ⟨r*s*p,by linear_combination -ht⟩
    norm_num at z
  obtain ⟨n,v,hv,hl,e⟩ := g.realized (s:=s) (by ring) (by positivity)
  exact ⟨n,v,hv,by linear_combination hl,e⟩

#print axioms split
#print axioms produce
end Pell
end ThreeCubesResearch.GUSquare

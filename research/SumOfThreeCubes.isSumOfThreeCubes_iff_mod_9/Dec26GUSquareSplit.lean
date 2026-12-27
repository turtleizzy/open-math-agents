import Dec26GUSquareMixed

/-! Separate both the pair sum and the auxiliary modulus according
to the two signs of a square root. -/
namespace ThreeCubesResearch.GUSquare

structure Split (f g p q u j l a b : ℤ) : Prop where
  cop : IsCoprime (f*p) (g*q)
  nz : u≠0
  main : f^2*p^3*j+g^2*q^3*l=8*u^3
  left : 4*u^2*a=f*p*j-g*q^2
  right : 4*u^2*b=f*p^2+g*q*l

namespace Split
variable {f g p q u j l a b s n : ℤ}

theorem sum (h : Split f g p q u j l a b) :
    f*p^2*a+g*q^2*b=2*u := by
  have nz := h.nz
  apply mul_left_cancel₀ (show 4*u^2≠0 by positivity)
  linear_combination f*p^2*h.left+g*q^2*h.right+h.main

theorem norm (h : Split f g p q u j l a b) (eq : f*g=3*s) :
    (f*p^2*a-u)^2+3*s*(a*b)*(p*q)^2=u^2 := by
  linear_combination f*p^2*a*h.sum-(a*b)*(p*q)^2*eq

theorem output (h : Split f g p q u j l a b) (eq : f*g=3*s) :
    ∃ d : ℤ, 2*(f*p^2*a-u)*(a*b)+3*s*(p*q)*d=1 := by
  have d1 : f*p∣1-2*(f*p^2*a-u)*(a*b) := by
    have c : IsCoprime (f*p) (g*q^2) :=
      h.cop.of_mul_right_left.mul_right h.cop.of_mul_right_right.pow_right
    apply c.dvd_of_dvd_mul_left
    exact ⟨j-6*u*p*a^2+2*f*p^3*a^3,by linear_combination h.left-2*(f*p^2*a-u)*a*h.sum⟩
  have d2 : g*q∣1-2*(f*p^2*a-u)*(a*b) := by
    have c : IsCoprime (g*q) (f*p^2) :=
      h.cop.symm.of_mul_right_left.mul_right h.cop.symm.of_mul_right_right.pow_right
    apply c.dvd_of_dvd_mul_left
    exact ⟨-l+6*u*q*b^2-2*g*q^3*b^3,by
      linear_combination -h.right-2*b*(f*p^2*a-g*q^2*b+u)*h.sum⟩
  obtain ⟨d,hd⟩ := h.cop.mul_dvd d1 d2
  exact ⟨d,by linear_combination -hd-p*q*d*eq⟩

theorem chart (h : Split f g p q u j l a b) (eq : f*g=3*s) :
    ∃ d v : ℤ, let F := 4*(a*b)^3+3*s*d^2
               2*(f*p^2*a-u)*(a*b)+3*s*(p*q)*d=1 ∧
                 P s F u v=a*b ∧ D s F u v (p*q)=d ∧
                 T s F u v (p*q)=f*p^2*a-u ∧ value s F u v (p*q)=1 := by
  obtain ⟨d,e⟩ := h.output eq
  exact ⟨d,_,e,inverse rfl e (h.norm eq)⟩

theorem index (h : Split f g p q u j l a b) (eq : f*g=3*s) (ne : s*(p*q)≠0)
    {F v : ℤ} (hp : P s F u v=a*b) (ht : T s F u v (p*q)=f*p^2*a-u) :
    8*u^2*v=j*l+p*q := by
  rw [T,hp] at ht
  have h₁ : 4*u^2*a*(4*u^2*b)=(f*p*j-g*q^2)*(f*p^2+g*q*l) := by rw [h.left,h.right]
  apply mul_left_cancel₀ (show 3*(s*(p*q))≠0 by positivity)
  linear_combination h₁-8*u^2*ht-f*p^2*h.left+g*q^2*h.right-
    4*u^2*h.sum+p*q*(j*l+p*q)*eq

theorem level (h : Split f g p q u j l a b) (eq : f*g=3*s) (ne : s*(p*q)≠0)
    {F v : ℤ} (hp : P s F u v=a*b) (ht : T s F u v (p*q)=f*p^2*a-u) :
    64*u^6*F=3*s*((j*l)^2+6*(p*q)*(j*l)-3*(p*q)^2)+
      4*(f^2*p^3*j-g^2*q^3*l) := by
  have hi := h.index eq ne hp ht
  have h₁ : 4*u^2*a*(4*u^2*b)=(f*p*j-g*q^2)*(f*p^2+g*q*l) := by rw [h.left,h.right]
  unfold P at hp
  linear_combination 64*u^4*hp+4*h₁+3*s*(8*u^2*v+j*l+p*q)*hi+
    4*p*q*(j*l-p*q)*eq

theorem sound (h : Split f g p q u j l a b) (eq : f*g=3*s) (ne : s*(p*q)≠0)
    (hn : 64*u^6*(4*n-s^3)=3*s*((j*l)^2+6*(p*q)*(j*l)-3*(p*q)^2)+
      4*(f^2*p^3*j-g^2*q^3*l)) :
    ∃ x y z : ℤ, x+y=s ∧ n=x^3+y^3+z^3 ∧ IsCoprime (s^3-4*n) (2*z) := by
  obtain ⟨d,v,_,hp,_,ht,hv⟩ := h.chart eq
  have nz := h.nz
  have e := mul_left_cancel₀ (show 64*u^6≠0 by positivity)
    (hn.trans (h.level eq ne hp ht).symm)
  apply GUSquare.sound (u:=u) (v:=v) (w:=p*q)
  rw [e]
  exact hv

#print axioms chart
#print axioms level
#print axioms sound
end Split
end ThreeCubesResearch.GUSquare

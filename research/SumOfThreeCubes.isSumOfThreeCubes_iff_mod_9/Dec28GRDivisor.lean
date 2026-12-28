import Dec28GRMoving

/-!
A finite divisor test for a nontrivial 27-transfer with proportional
directions. It has only one test for a perfect cube after the divisors.
-/

namespace ThreeCubesResearch.GRMoving

variable {p q n X Z Y x z y a d e m B C : ℤ}

def Shared (n : ℤ) := ∃ p q X Z Y x z y : ℤ,
  p≠0 ∧ q≠0 ∧ IsCoprime p q ∧ diff p q≠0 ∧
  X^3+Z^3+Y^3=27*n ∧ x^3+z^3+y^3=n ∧
  q*(X+Z)=p*(x+z) ∧ q*Y=p*y

structure Divisors (n p q m a B C Y : ℤ) : Prop where
  hp : p≠0
  hq : q≠0
  coprime : IsCoprime p q
  hdiff : diff p q≠0
  level : 108*n=p*q*m
  product : diff p q*m=81*a*B*C
  source : 4*q∣C-B-2*q*p*a
  target : 4*p∣C+B-2*p*q*a
  cube : 108*p^2*q^2*rem a Y=81*a*(B^2+C^2)+2*m*plus p q

theorem System.of_divisors (hp : p≠0) (hq : q≠0) (hl : 108*n=p*q*m)
    (h₁ : diff p q*m=81*a*b p q d e*c p q d e)
    (h₂ : 108*p^2*q^2*rem a Y=81*a*(b p q d e^2+c p q d e^2)+2*m*plus p q) :
    System p q a Y d e n m := by
  unfold diff plus b c at *
  refine ⟨hl,?_,?_⟩
  · apply mul_left_cancel₀ (show 108*q^2≠0 by positivity)
    linear_combination h₂-2*h₁
  · apply mul_left_cancel₀ (show 4*p^2≠0 by positivity)
    linear_combination h₂+2*h₁

theorem Divisors.realize (r : Divisors n p q m a B C Y) : Shared n := by
  obtain ⟨i,hi⟩ := r.source
  obtain ⟨j,hj⟩ := r.target
  let D := p*a+2*i
  let E := q*a+2*j
  have hB : B=b p q D E := by
    unfold b D E
    apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
    linear_combination hj-hi
  have hC : C=c p q D E := by
    unfold c D E
    apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
    linear_combination hj+hi
  subst B C
  have s := System.of_divisors r.hp r.hq r.level r.product r.cube
  have h₁ := s.first
  have h₂ := s.second
  unfold rem D at h₁
  unfold rem E at h₂
  refine ⟨p,q,i,-p*a-i,p*Y,j,-q*a-j,q*Y,r.hp,r.hq,r.coprime,r.hdiff,?_,?_,
    by ring,by ring⟩
  · apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    linear_combination p*h₁-s.level
  · apply mul_left_cancel₀ (by decide : (108:ℤ)≠0)
    linear_combination q*h₂-s.level

theorem shared_iff : Shared n ↔ ∃ p q m a B C Y : ℤ, Divisors n p q m a B C Y := by
  constructor
  · rintro ⟨p,q,X,Z,Y,x,z,y,hp,hq,hc,hd,hX,hx,hs,ht⟩
    obtain ⟨a,V,m,hA,hB,_,_,s⟩ := normalize hp hq hc hX hx hs ht
    refine ⟨p,q,m,a,b p q (X-Z) (x-z),c p q (X-Z) (x-z),V,
      hp,hq,hc,hd,s.level,s.product,?_,?_,s.quadratic⟩
    · unfold b c
      exact ⟨X,by linear_combination -2*q*hA⟩
    · unfold b c
      exact ⟨x,by linear_combination -2*p*hB⟩
  · rintro ⟨p,q,m,a,B,C,Y,r⟩
    exact r.realize

#print axioms System.of_divisors
#print axioms Divisors.realize
#print axioms shared_iff

end ThreeCubesResearch.GRMoving

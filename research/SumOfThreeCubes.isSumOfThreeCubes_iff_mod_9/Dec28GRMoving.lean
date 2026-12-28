import Dec28GRRay

/-!
Integral equations for a direction rescaled by an arbitrary rational
number p/q when passing from n to 27n. The size of p/q is unrestricted.
-/

namespace ThreeCubesResearch.GRMoving

variable {p q n X Z Y x z y a d e m f g k α β γ : ℤ}

def rem (a Y : ℤ) := 4*Y^3-a^3
def diff (p q : ℤ) := (3*q)^3-p^3
def plus (p q : ℤ) := (3*q)^3+p^3
def b (p q d e : ℤ) := p*e-q*d
def c (p q d e : ℤ) := p*e+q*d

structure System (p q a Y d e n m : ℤ) : Prop where
  level : 108*n=p*q*m
  first : p^2*rem a Y-3*a*d^2=q*m
  second : 27*q^2*rem a Y-81*a*e^2=p*m

structure Assignment (p q a d e m f g k α β γ : ℤ) : Prop where
  diff_eq : diff p q=f*g*k
  cofactor : m=α*β*γ
  pair : 81*a=f*α
  minus : b p q d e=g*β
  add : c p q d e=k*γ

theorem normalize (hp : p≠0) (hq : q≠0) (hc : IsCoprime p q)
    (h₁ : X^3+Z^3+Y^3=27*n) (h₂ : x^3+z^3+y^3=n)
    (hs : q*(X+Z)=p*(x+z)) (ht : q*Y=p*y) :
    ∃ a y₀ m : ℤ, X+Z= -p*a ∧ x+z= -q*a ∧ Y=p*y₀ ∧ y=q*y₀ ∧
      System p q a y₀ (X-Z) (x-z) n m := by
  obtain ⟨i,hi⟩ := hc.symm.dvd_of_dvd_mul_left (show q∣p*(x+z) from ⟨_,hs.symm⟩)
  obtain ⟨j,hj⟩ := hc.symm.dvd_of_dvd_mul_left (show q∣p*y from ⟨_,ht.symm⟩)
  have hI : X+Z=p*i := by apply mul_left_cancel₀ hq;linear_combination hs+p*hi
  have hJ : Y=p*j := by apply mul_left_cancel₀ hq;linear_combination ht+p*hj
  have f₁ : 108*n=p*(p^2*rem (-i) j-3*(-i)*(X-Z)^2) := by
    unfold rem
    rw [hJ] at h₁
    linear_combination -4*h₁+((X+Z)^2+(X+Z)*(p*i)+(p*i)^2+3*(X-Z)^2)*hI
  have f₂ : 108*n=q*(27*q^2*rem (-i) j-81*(-i)*(x-z)^2) := by
    unfold rem
    rw [hj] at h₂
    linear_combination -108*h₂+27*((x+z)^2+(x+z)*(q*i)+(q*i)^2+3*(x-z)^2)*hi
  obtain ⟨m,hm⟩ := hc.mul_dvd (show p∣108*n from ⟨_,f₁⟩) (show q∣108*n from ⟨_,f₂⟩)
  refine ⟨-i,j,m,by linear_combination hI,by linear_combination hi,hJ,hj,hm,?_,?_⟩
  · apply mul_left_cancel₀ hp;linear_combination hm-f₁
  · apply mul_left_cancel₀ hq;linear_combination hm-f₂

theorem System.product (r : System p q a Y d e n m) :
    diff p q*m=81*a*b p q d e*c p q d e := by
  unfold diff b c
  linear_combination p^2*r.second-27*q^2*r.first

theorem System.quadratic (r : System p q a Y d e n m) :
    108*p^2*q^2*rem a Y=81*a*(b p q d e^2+c p q d e^2)+2*m*plus p q := by
  unfold plus b c
  linear_combination 2*p^2*r.second+54*q^2*r.first

theorem System.choose (r : System p q a Y d e n m) (h : diff p q≠0) :
    ∃ f g k α β γ, Assignment p q a d e m f g k α β γ := by
  have ht : diff p q∣81*a*b p q d e*c p q d e := ⟨m,r.product.symm⟩
  obtain ⟨s,k,hs,⟨γ,hγ⟩,hk⟩ := exists_dvd_and_dvd_of_dvd_mul ht
  obtain ⟨f,g,⟨α,hα⟩,⟨β,hβ⟩,hg⟩ := exists_dvd_and_dvd_of_dvd_mul hs
  have hh : diff p q=f*g*k := by rw [hk,hg]
  refine ⟨f,g,k,α,β,γ,hh,?_,hα,hβ,hγ⟩
  apply mul_left_cancel₀ h
  rw [r.product,hh,hα,hβ,hγ]
  ring

theorem System.formula (r : System p q a Y d e n m)
    (t : Assignment p q a d e m f g k α β γ) :
    108*p^2*q^2*rem a Y=α*(f*g^2*β^2+2*plus p q*β*γ+f*k^2*γ^2) := by
  rw [r.quadratic,t.cofactor,t.pair,t.minus,t.add]
  ring

theorem System.nonzero (r : System p q a Y d e n m) (h : diff p q≠0) (hn : n≠0) :
    m≠0 ∧ a≠0 ∧ b p q d e ≠ 0 ∧ c p q d e ≠ 0 ∧ rem a Y≠0 := by
  have hm : m≠0 := by intro t;have he := r.level;rw [t,mul_zero] at he;omega
  have f := mul_ne_zero h hm
  rw [r.product] at f
  simp only [ne_eq,mul_eq_zero,not_or] at f
  have ha := f.1.1.2
  refine ⟨hm,ha,f.1.2,f.2,?_⟩
  intro he
  unfold rem at he
  have h₁ : a^3+a^3+(-2*Y)^3=0 := by linear_combination -2*he
  have h₂ : (a:ℚ)^3+a^3+(-2*(Y:ℚ))^3=0 := by exact_mod_cast h₁
  have h₃ : (a:ℚ)≠0 := by exact_mod_cast ha
  rcases GRConic.cyclic h₂ with ⟨b,c⟩|⟨b,c⟩|⟨b,c⟩ <;> apply h₃ <;> linarith

#print axioms normalize
#print axioms System.product
#print axioms System.quadratic
#print axioms System.choose
#print axioms System.formula
#print axioms System.nonzero

end ThreeCubesResearch.GRMoving

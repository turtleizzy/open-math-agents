import Dec26GUOppPlane

/-! A determinant-one subfamily. One cubic divisibility automatically
makes the two other quotients integral. -/
namespace ThreeCubesResearch.GUOpp

structure Row (a b x y u : ℤ) : Prop where
  det : a*x-b*y=1
  norm : (a*x+b*y)*u=a^3+2*b^3

namespace Row

variable {a b x y u s n : ℤ}

theorem units (h : Row a b x y u) :
    IsCoprime (a*x+b*y) (2*x) ∧ IsCoprime (a*x+b*y) (2*y) :=
  ⟨⟨-1,a,by linear_combination h.det⟩,⟨1,-b,by linear_combination h.det⟩⟩

theorem ne (h : Row a b x y u) : a*x+b*y≠0 := by
  intro e
  have g : (2:ℤ)∣1 := ⟨a*x,by linear_combination -h.det-e⟩
  norm_num at g

theorem norm₁ (h : Row a b x y u) :
    (2*x)^3*(a^3+2*b^3)=(a*x+b*y+1)^3+16*(b*x)^3 := by
  rw [show a*x+b*y+1=2*a*x by linear_combination -h.det]
  ring

theorem norm₂ (h : Row a b x y u) :
    4*y^3*(a^3+2*b^3)=(a*x+b*y-1)^3+4*(a*y)^3 := by
  rw [show a*x+b*y-1=2*b*y by linear_combination h.det]
  ring

theorem asSection (h : Row a b x y (6*s)) (ha : 2∣a) :
    ∃ P D : ℤ, Section s a b 2 x y (a*x+b*y) P D ∧ 2∣s+D := by
  let r := a*x+b*y
  obtain ⟨c,hc⟩ := ha
  have ep : a*y^2+2*b*x^2=2*(2*x^2*y^2*(6*s)-c*(r+2)*y^2-b*(r-2)*x^2)*r := by
    have ex : 2*a*x=r+1 := by unfold r;linear_combination h.det
    have ey : 2*b*y=r-1 := by unfold r;linear_combination -h.det
    have e : 4*x^2*y^2*(6*s)*r=a*(r+1)^2*y^2+2*b*(r-1)^2*x^2 := by
      rw [←ex,←ey]
      unfold r
      linear_combination 4*x^2*y^2*h.norm
    linear_combination -e-(r+2)*r*y^2*hc
  have ed : y^3-2*x^3=(8*x^3*y^3*(6*s)-(r^2+3*r+3)*y^3-
      2*(r^2-3*r+3)*x^3)*r := by
    have ex : 2*a*x=r+1 := by unfold r;linear_combination h.det
    have ey : 2*b*y=r-1 := by unfold r;linear_combination -h.det
    have e : 8*x^3*y^3*(6*s)*r=(r+1)^3*y^3+2*(r-1)^3*x^3 := by
      rw [←ex,←ey]
      unfold r
      linear_combination 8*x^3*y^3*h.norm
    linear_combination -e
  refine ⟨_,_,⟨h.ne,rfl,by linear_combination -h.norm,ed,ep⟩,?_⟩
  have h₁ : ¬(2:ℤ)∣b := by
    rintro ⟨k,hk⟩
    have g : (2:ℤ)∣1 := ⟨c*x-k*y,by linear_combination -h.det+x*hc-y*hk⟩
    norm_num at g
  have h₂ : ¬(2:ℤ)∣y := by
    rintro ⟨k,hk⟩
    have g : (2:ℤ)∣1 := ⟨c*x-b*k,by linear_combination -h.det+x*hc-b*hk⟩
    norm_num at g
  have h₃ : ¬(2:ℤ)∣s := by
    rintro ⟨k,hk⟩
    have g : (2:ℤ)∣b^3 := by
      refine ⟨3*k*(a*x+b*y)-2*c^3,?_⟩
      have hg := h.norm
      rw [hc,hk] at hg
      rw [hc]
      apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
      linear_combination -hg
    exact h₁ (Int.prime_two.dvd_of_dvd_pow g)
  have hy : ¬(2:ℤ)∣y^3 := mt Int.prime_two.dvd_of_dvd_pow h₂
  have oddD : ¬(2:ℤ)∣8*x^3*y^3*(6*s)-(r^2+3*r+3)*y^3-
      2*(r^2-3*r+3)*x^3 := by
    rintro ⟨k,hk⟩
    exact hy ⟨x^3+k*r,by linear_combination ed+r*hk⟩
  omega

theorem produce (h : Row a b x y (6*s)) (ha : 2∣a) :
    ∃ n D X Y Z : ℤ, X+Y=s ∧ X-Y=D ∧ n=X^3+Y^3+Z^3 ∧
      (a*x+b*y)*D=y^3-2*x^3 ∧ 2*(s^3-4*n)=2*x^3+y^3+3*D := by
  obtain ⟨P,D,hh,⟨X,e⟩⟩ := h.asSection ha
  have g := hh.residual
  rw [h.det] at g
  refine ⟨X^3+(s-X)^3+(-P)^3,D,X,s-X,-P,by ring,by omega,rfl,?_,?_⟩
  · linear_combination -hh.diff
  rw [show D=2*X-s by omega] at g ⊢
  apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
  linear_combination g

#print axioms produce
end Row
end ThreeCubesResearch.GUOpp

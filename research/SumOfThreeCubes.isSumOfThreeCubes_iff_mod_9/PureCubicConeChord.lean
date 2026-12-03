import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace ThreeCubesResearch.PureCubicConeChord

def model {R : Type*} [CommRing R] (π e k x y U w : R) : R :=
  let z:=π*U-x-y
  e*U^3-π*U*(x*y+y*z+z*x)+x*y*z-k*w^3

def cone {R : Type*} [CommRing R] (ε x y U w : R) : R :=
  (U-ε*w)^3-x*y*(x+y)

theorem change_coordinates {R : Type*} [CommRing R] (π e k x y U w : R)
    (ram : π^3=3*e) :
    x^3+y^3+(π*U-x-y)^3-3*k*w^3=3*model π e k x y U w := by
  unfold model;linear_combination U^3*ram

theorem residue_cone {R : Type*} [CommRing R] [CharP R 3] (ε x y U w : R) :
    model 0 1 (ε^3) x y U w=cone ε x y U w := by
  unfold model cone
  linear_combination ((ε*w)*U^2-ε^2*w^2*U)*(by exact CharP.cast_eq_zero R 3 : (3:R)=0)

theorem special_line {R : Type*} [CommRing R] [CharP R 3]
    (ε x U w a b V z s t : R) (hs : cone ε x x U w=0) (hp : cone ε a b V z=0) :
    cone ε (s*x+t*a) (s*x+t*b) (s*U+t*V) (s*w+t*z)= -x*(a-b)^2*s*t^2 := by
  unfold cone at *
  have hc : (3:R)=0 := CharP.cast_eq_zero R 3
  linear_combination s^3*hs+t^3*hp+
    ((U-ε*w)^2*(V-ε*z)*s^2*t+(U-ε*w)*(V-ε*z)^2*s*t^2-
      x^2*(a+b)*s^2*t-2*x*a*b*s*t^2)*hc

theorem cube_near_unit {R : Type*} [CommRing R] {p D : R} (h3 : (3:R)=p^3*D)
    (ε A : R) : (ε+p*A)^3=ε^3+p^3*(D*ε^2*p*A+D*ε*p^2*A^2+A^3) := by
  linear_combination (ε^2*p*A+ε*p^2*A^2)*h3

/-- A putative lift of the vertex has x=pX, y=pY, z=pZ, U=ε+pA, w=1.
    Here π=p²u with u a unit and k=ε³+3K. -/
theorem vertex_impossible {R : Type*} [CommRing R] [IsDomain R] {p D u ε : R}
    (prime : Prime p) (h3 : (3:R)=p^3*D) (hu : ¬p∣u) (he : ¬p∣ε)
    (A X Y Z K : R) :
    (1-p^2*u+(p^2*u)^2)*(ε+p*A)^3 -
      p^2*u*(ε+p*A)*((p*X)*(p*Y)+(p*Y)*(p*Z)+(p*Z)*(p*X))+
      (p*X)*(p*Y)*(p*Z)≠ε^3+3*K := by
  intro eq
  let C:=D*ε^2*p*A+D*ε*p^2*A^2+A^3
  let Q:=X*Y+Y*Z+Z*X
  let B:=(1-p^2*u+(p^2*u)^2)*C+p*u^2*ε^3-p*u*(ε+p*A)*Q+X*Y*Z-D*K
  have hv : p^2*(u*ε^3)=p^2*(p*B) := by
    dsimp [B,C,Q]
    linear_combination -eq+(1-p^2*u+(p^2*u)^2)*cube_near_unit h3 ε A-K*h3
  have hh := mul_left_cancel₀ (pow_ne_zero 2 prime.ne_zero) hv
  have hdiv : p∣u*ε^3 := ⟨B,hh⟩
  exact he (prime.dvd_of_dvd_pow ((prime.dvd_mul.mp hdiv).resolve_left hu))

theorem different_residues :
    ∀ (x y z : ZMod 3), x+y+z=0 → (x=y ↔ x=z) := by decide

theorem pure_affine_residue :
    ∀ (a b k : ZMod 3), a≠0 → b≠0 → 2*a*b^2=k →
    a+b≠a-b ∧ ((a+b=0 ∧ a-b=k ∧ a= -k) ∨
      (a-b=0 ∧ a+b=k ∧ a= -k)) := by decide

theorem mixed_reflection {R : Type*} [CommRing R] (θ ω a b : R) (ht : θ^3=2) :
    (a+b)+(a-b)+(-ω*θ)^2*(-θ*a)=2*a*(1-ω^2) ∧
    (a+b)^2+(a-b)^2+(-ω*θ)*(-θ*a)^2=2*b^2+2*a^2*(1-ω) := by
  exact ⟨by linear_combination -ω^2*a*ht,by linear_combination -ω*a^2*ht⟩

theorem compact_model {R : Type*} [CommRing R] (π e k x y U w : R) :
    model π e k x y U w =
      e*U^3+π*U*(x+y)^2-π^2*U^2*(x+y)-x*y*(x+y)-k*w^3 := by
  unfold model;ring

theorem ruling_expansion {R : Type*} [CommRing R] {p D : R} (h3 : (3:R)=p^3*D)
    (q ε K x w A B : R) :
    let π:=p^2*q
    let e:=1-π+π^2
    let U0:=ε*w-x
    let U:=U0+p*B
    p^3 ∣ model π e (ε^3+3*K) x (x+p*A) U w -
      p^2*(-x*A^2+q*ε*w*(x^2-ε^2*w^2)) := by
  dsimp only
  let u:=ε*w-x
  let v:=u+p*B
  let e:=1-p^2*q+(p^2*q)^2
  let c:=D*u^2*p*B+D*u*p^2*B^2+B^3
  let s0:= -ε^2*w^2*x+ε*w*x^2-x^3-K*w^3
  use e*c+p*q^2*u^3+q*(4*x^2*B+(4*x*A+p*A^2)*v)-
      p*q^2*v^2*(2*x+p*A)+D*(s0-p*A*x^2+p^2*q*(ε^2*w^2*x-x^3))
  rw [compact_model]
  dsimp [c,v,e,u,s0]
  linear_combination
    (1-p^2*q+(p^2*q)^2)*cube_near_unit h3 (ε*w-x) B +
    (-ε^2*w^2*x+ε*w*x^2-x^3-K*w^3-p*A*x^2+
      p^2*q*(ε^2*w^2*x-x^3))*h3

theorem ruling_simple {F : Type*} [Field F] [CharP F 3] (q ε α β t : F)
    (hq : q≠0) (he : ε≠0) (small : t^3=t) (sign : ε^2=1)
    (root : -(α+β*t)^2+q*ε*t*(1-ε^2*t^2)=0) :
    -2*β*(α+β*t)+q*ε*(1-3*ε^2*t^2)≠0 := by
  have hh : t*(1-ε^2*t^2)=0 := by rw [sign];linear_combination -small
  have ha : (α+β*t)^2=0 := by linear_combination -root+q*ε*hh
  have hh0 : α+β*t=0 := by simpa using ha
  have h3 : (3:F)=0 := CharP.cast_eq_zero F 3
  simp [hh0,h3,hq,he]

end ThreeCubesResearch.PureCubicConeChord

#print axioms ThreeCubesResearch.PureCubicConeChord.change_coordinates
#print axioms ThreeCubesResearch.PureCubicConeChord.residue_cone
#print axioms ThreeCubesResearch.PureCubicConeChord.special_line
#print axioms ThreeCubesResearch.PureCubicConeChord.cube_near_unit
#print axioms ThreeCubesResearch.PureCubicConeChord.vertex_impossible
#print axioms ThreeCubesResearch.PureCubicConeChord.different_residues
#print axioms ThreeCubesResearch.PureCubicConeChord.pure_affine_residue
#print axioms ThreeCubesResearch.PureCubicConeChord.mixed_reflection

#print axioms ThreeCubesResearch.PureCubicConeChord.compact_model
#print axioms ThreeCubesResearch.PureCubicConeChord.ruling_expansion
#print axioms ThreeCubesResearch.PureCubicConeChord.ruling_simple

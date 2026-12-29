import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.ZMod.Basic

/-! Algebra for the Kummer character used at the two related twists. -/
namespace ThreeCubesResearch.AGI.Characters

section General
variable {R : Type*} [CommRing R]

theorem substitution (q a n u t : R) :
    (q*t+a*u)^3-n*u^3 =
      q*(q^2*t^3+3*q*a*t^2*u+3*a^2*t*u^2)+(a^3-n)*u^3 := by
  ring

theorem quotient {X Y d : R} (h : X^3+Y^3=d) :
    (-X^3)*(-X^3+d)=(-X*Y)^3 := by
  rw [← h]
  ring

def A (w : R) := 1+3*w-6*w^2+w^3
def B (w : R) := -1+6*w-3*w^2-w^3
def Q (w : R) := 1-w+w^2

theorem coordinates (w : R) :
    A w+B w=9*w*(1-w) ∧
    A w^3+B w^3=w*(1-w)*(3*Q w)^3 := by
  unfold A B Q
  constructor <;> ring

theorem expression {ζ : R} (hζ : ζ^2+ζ+1=0) (w : R) :
    A w+ζ*B w=(1-ζ)*(1+ζ*w)^3 := by
  unfold A B
  linear_combination (w^3*ζ^2+(3*w^2-2*w^3)*ζ+(3*w-6*w^2+w^3))*hζ

theorem parameter (R₀ S d : R) (h : S*(S+d)=R₀^3) :
    (-S)*(S+d)*(-d)^3 = d*R₀^3*d^2 := by
  linear_combination d^3*h

theorem factor {ζ : R} (hζ : ζ^2+ζ+1=0) (a b : R) :
    (a+b)*(a+ζ*b)*(a+ζ^2*b)=a^3+b^3 := by
  linear_combination (a+b)*b*(a+(ζ-1)*b)*hζ

theorem charts {ζ : R} (hζ : ζ^2+ζ+1=0) {a b c d : R}
    (h : a^3+b^3=d*c^3) :
    (-ζ^2*(a+ζ*b))*((a+b)*(a+ζ^2*b)^2)=
      (-ζ^2*d)*c^3*(a+ζ^2*b) ∧
    (-ζ*(a+ζ^2*b))*((a+b)*(a+ζ*b)^2)=
      (-ζ*d)*c^3*(a+ζ*b) := by
  have he := (factor hζ a b).trans h
  constructor
  · linear_combination -ζ^2*(a+ζ^2*b)*he
  · linear_combination -ζ*(a+ζ*b)*he

theorem deltaOne {ζ : R} (hζ : ζ^2+ζ+1=0) (a b : R) :
    -ζ^2*(a+ζ*b)-(a+ζ^2*b)=ζ*(a+b) := by
  linear_combination -(a+ζ*b)*hζ

/-- Residual point of a tangent in direction P+uK. -/
theorem tangent {p q r a b c n u : R}
    (hf : p^3+q^3+r^3=n*u^3)
    (ht : p^2*a+q^2*b+r^2*c = -n*u^2) :
    let T := a^3+b^3+c^3+n
    let H := 3*(p*a^2+q*b^2+r*c^2-n*u)
    (T*p-H*a)^3+(T*q-H*b)^3+(T*r-H*c)^3=n*(H+u*T)^3 := by
  intro T H
  have ht' : T=a^3+b^3+c^3+n := rfl
  have hh : H=3*(p*a^2+q*b^2+r*c^2-n*u) := rfl
  linear_combination T^3*hf-3*T^2*H*ht+H^3*ht'-H^2*T*hh

theorem nonflex {v x y a : R} (hv : v^3=x^3+y^3)
    (ha : v^2*a = -x^2) :
    v^3*(v*a^2-x) = -x*y^3 := by
  linear_combination (v^2*a-x^2)*ha-x*hv

end General

section Fields

variable {K : Type*} [Field K]

def cubeChart (a b : K) : Prop := b ≠ 0 ∧ ∃ u : K, a=b*u^3

private theorem atFlex {ζ b d : K} (hζ : ζ^2+ζ+1=0) (hne : ζ ≠ 1)
    (hb : b ≠ 0) :
    cubeChart (-ζ^2*d^3) ((-ζ*b+b)*(-ζ*b+ζ^2*b)^2) := by
  have hz : ζ ≠ 0 := by
    intro h
    simp [h] at hζ
  have hw : 1-ζ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hm : (-ζ*b+b)*(-ζ*b+ζ^2*b)^2=ζ^2*((1-ζ)*b)^3 := by ring
  rw [hm]
  refine ⟨mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ (mul_ne_zero hw hb)),
    -d/((1-ζ)*b), ?_⟩
  field_simp

/-- At a good prime where the level reduces to a nonzero cube, all three
boundary points have trivial class. The last chart represents the inverse. -/
theorem boundary {ζ a b : K} (hζ : ζ^2+ζ+1=0) (hne : ζ ≠ 1)
    (h : a^3+b^3=0) (hb : b ≠ 0) (d : K) :
    cubeChart (-ζ^2*(a+ζ*b)) (a+ζ^2*b) ∨
    cubeChart (-ζ^2*d^3) ((a+b)*(a+ζ^2*b)^2) ∨
    cubeChart (-ζ*d^3) ((a+b)*(a+ζ*b)^2) := by
  have htwo : ζ^2 ≠ 1 := by
    intro hn
    have h3 : ζ^3=1 := by linear_combination (ζ-1)*hζ
    exact hne (by linear_combination h3-ζ*hn)
  rcases mul_eq_zero.mp ((factor hζ a b).trans h) with h1 | h2
  · rcases mul_eq_zero.mp h1 with h1 | h1
    · left
      have hs : a+ζ^2*b=(ζ^2-1)*b := by linear_combination h1
      refine ⟨hs.symm ▸ mul_ne_zero (sub_ne_zero.mpr htwo) hb, 1, ?_⟩
      linear_combination deltaOne hζ a b+ζ*h1
    · right; left
      rw [show a = -ζ*b by linear_combination h1]
      exact atFlex hζ hne hb
  · right; right
    have hfour : (ζ^2)^2=ζ := by linear_combination ζ*(ζ-1)*hζ
    have hζ' : (ζ^2)^2+ζ^2+1=0 := by linear_combination hfour+hζ
    have hx := atFlex (d := d) hζ' htwo hb
    rw [hfour] at hx
    rw [show a = -(ζ^2)*b by linear_combination h2]
    exact hx

end Fields

theorem charInert (i j x y : ZMod 3) :
    i*x+j*(2*y)=2*(2*i*x+j*y) := by
  have h : (3 : ZMod 3) = 0 := by decide
  linear_combination -(i*x)*h

theorem charSplit (i j x y : ZMod 3) :
    i*x+j*y=2*i*(2*x)+j*y := by
  have h : (3 : ZMod 3) = 0 := by decide
  linear_combination -(i*x)*h

theorem jordanTrace {K : Type*} [Field K] (a b c d : K)
    (h₁ : a=a+c) (h₂ : a+b=b+d) (hsing : a*d-b*c=0) :
    a+d=0 := by
  have hc : c=0 := by linear_combination -h₁
  have hd : d=a := by linear_combination -h₂
  rw [hc,hd] at hsing
  have ha : a=0 := by
    have hi : a*a=0 := by linear_combination hsing
    exact (mul_eq_zero.mp hi).elim id id
  simp only [hd,ha,add_zero]

theorem linked {i j : ZMod 3} (h : i+j*2=0) (hne : i ≠ 0 ∨ j ≠ 0) :
    i=j ∧ j ≠ 0 := by
  have hz : (3 : ZMod 3) = 0 := by decide
  have he : i=j := by linear_combination h-j*hz
  exact ⟨he, fun hh => hne.elim (fun h' => h' (he.trans hh)) (fun h' => h' hh)⟩

end ThreeCubesResearch.AGI.Characters

open ThreeCubesResearch.AGI.Characters
#print axioms substitution
#print axioms quotient
#print axioms coordinates
#print axioms expression
#print axioms parameter
#print axioms factor
#print axioms charts
#print axioms deltaOne
#print axioms boundary
#print axioms charInert
#print axioms charSplit
#print axioms linked
#print axioms jordanTrace

#print axioms tangent
#print axioms nonflex

namespace ThreeCubesResearch.AGI.Characters

theorem exampleLevel :
    (59:ℤ)^3 - (-39)*6^3 = 47*4549 ∧
    (60:ℤ)^3 + (-13)^3 = 47*4549 ∧
    (59:ℤ)^2*96 + (-60)^2*(-93) + 13^2*12 = -(-39)*6^2 ∧
    (96:ℤ)^3+(-93)^3+12^3-39 = 82068 ∧
    3*((59:ℤ)*96^2-60*(-93)^2+13*12^2+39*6) = 80730 ∧
    (80730:ℤ)+6*82068 = 6*95523 ∧
    (82068:ℤ)*59-80730*96=6*(-484678) ∧
    (82068:ℤ)*(-60)-80730*(-93)=6*430635 ∧
    (82068:ℤ)*13-80730*12=6*16354 ∧
    (-484678:ℤ)^3 + 430635^3 + 16354^3 = (-39)*95523^3 ∧
    (95523:ℤ)=3*17*1873 ∧
    (484678:ℤ)%3 ≠ 0 ∧ (484678:ℤ)%17 ≠ 0 ∧ (484678:ℤ)%1873 ≠ 0 := by decide

#print axioms exampleLevel
end ThreeCubesResearch.AGI.Characters

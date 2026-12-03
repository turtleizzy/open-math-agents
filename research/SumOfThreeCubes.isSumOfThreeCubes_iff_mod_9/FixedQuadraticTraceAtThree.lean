import FixedQuadraticTangent
import Mathlib.Data.ZMod.Basic

namespace ThreeCubesResearch.FixedQuadraticTraceAtThree

abbrev Pair := ZMod 3 × ZMod 3

def times (a b : Pair) : Pair := (a.1*b.1-a.2*b.2,a.2*b.1+a.1*b.2)

set_option synthInstance.maxSize 3000 in
theorem inert_residues :
    ∀ a b c : Pair, a+b+c=0 → times (times a b) c=(1,0) →
    (a=(1,0) ∧ b=(1,0) ∧ c=(1,0)) ∨
    (a.1= -1 ∧ b.1= -1 ∧ c.1= -1 ∧ a.2+b.2+c.2=0 ∧
     (a.2≠0 ∨ b.2≠0 ∨ c.2≠0) ∧ (a.2=0 ∨ b.2=0 ∨ c.2=0)) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ ⟨c,r⟩
  revert a p b q c r
  decide +kernel

def red : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide : 3∣9) _

theorem directions :
    ∀ a b c : ZMod 9, (red a≠0 ∨ red b≠0 ∨ red c≠0) →
      ((red a+red b+red c≠0 ∧ red (a^3+b^3+c^3)≠0) ∨
       (red a=red b ∧ red b=red c ∧ red c≠0 ∧
        ((a^3+b^3+c^3)=3 ∨ (a^3+b^3+c^3)= -3)) ∨
       ((red a=0 ∨ red b=0 ∨ red c=0) ∧ red a+red b+red c=0 ∧
        a^3+b^3+c^3=0 ∧ (red a)^2+(red b)^2+(red c)^2= -1)) := by
  decide +kernel

theorem rational_residues :
    ∀ (s x y z : ZMod 3), s≠0 → x+y+z=0 → x*y*z=s → x=s ∧ y=s ∧ z=s := by decide

theorem conjugate_chord {R : Type*} [CommRing R] (a b c u v w d n t : R)
    (imag : 3*(a^2*u+b^2*v+c^2*w)+d*(u^3+v^3+w^3)=0)
    (real : a^3+b^3+c^3+3*d*(a*u^2+b*v^2+c*w^2)=n) :
    (a+t*u)^3+(b+t*v)^3+(c+t*w)^3-n =
    (t^2-d)*((u^3+v^3+w^3)*t+3*(a*u^2+b*v^2+c*w^2)) := by
  linear_combination real + t*imag

theorem sharp_trace :
    (1:ℤ)^3+1^3+1^3-3*(1+4)= -12 ∧
    (1:ℤ)^3+2^3=9 ∧ (-2:ℤ)^3+(-7)^3+3^3= -12*3^3 := by decide

theorem global_six {a b c d l : ℤ} (imag : a^2+b^2-2*c^2=2*d*l^2) :
    2∣a+b ∧ ∃ h : ℤ, 2*h=a+b+4*c ∧
      (a+h)^3+(b+h)^3+(c-2*h)^3 =
      a^3+b^3+c^3+3*d*l^2*(a+b+4*c) := by
  have ha : a%2=a^2%2 := by rw [pow_two,Int.mul_emod]; rcases Int.emod_two_eq_zero_or_one a with h|h <;> simp [h]
  have hb : b%2=b^2%2 := by rw [pow_two,Int.mul_emod]; rcases Int.emod_two_eq_zero_or_one b with h|h <;> simp [h]
  have hab : 2∣a+b := by
    have hs : a^2+b^2 = 2*(d*l^2+c^2) := by linear_combination imag
    omega
  obtain ⟨j,hj⟩ := hab
  refine ⟨⟨j,hj⟩,j+2*c,by omega,?_⟩
  linear_combination 3*(j+2*c)*imag + 3*(j+2*c)^2*hj +
    3*d*l^2*(-hj)

def seed (a b c l w n : ℤ) : Prop :=
  a^2+b^2+w*c^2 = l^2*(2+w^3) ∧
  a^3+b^3+c^3-9*l^2*(a+b+w^2*c)=n
instance (a b c l w n : ℤ) : Decidable (seed a b c l w n) := by
  unfold seed;infer_instance

theorem fixed_ramified_seeds :
    seed (-5) 1 7 5 1 (-456) ∧ seed (-5) 1 1 3 1 120 ∧ seed (-5) 1 (-5) 2 (-2) 615 := by decide

theorem field_residue_expansion {R : Type*} [CommRing R] (s a b c : R) :
    let x:=s+3*a
    let y:=s+3*b
    let z:=s+3*c
    (x+y+4*z)^2+8*(x^2+y^2-2*z^2) =
    3*s*(a+b+c)+9*((2*s+a+b+4*c)^2+8*(a^2+b^2-2*c^2)+
      5*s*(a+b)-11*s*c) := by dsimp;ring

end ThreeCubesResearch.FixedQuadraticTraceAtThree

#print axioms ThreeCubesResearch.FixedQuadraticTraceAtThree.inert_residues
#print axioms ThreeCubesResearch.FixedQuadraticTraceAtThree.directions
#print axioms ThreeCubesResearch.FixedQuadraticTraceAtThree.rational_residues
#print axioms ThreeCubesResearch.FixedQuadraticTraceAtThree.conjugate_chord
#print axioms ThreeCubesResearch.FixedQuadraticTraceAtThree.sharp_trace

#print axioms ThreeCubesResearch.FixedQuadraticTraceAtThree.global_six

#print axioms ThreeCubesResearch.FixedQuadraticTraceAtThree.fixed_ramified_seeds
#print axioms ThreeCubesResearch.FixedQuadraticTraceAtThree.field_residue_expansion

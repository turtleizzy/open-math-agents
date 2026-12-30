import Dec29ICNSextic
import Mathlib.Data.ZMod.Basic

/-! Congruence choices and removal of the fixed powers from the binary sextic. -/

namespace ThreeCubesResearch.ICN.Sextic

theorem at_two : ∀ n : ZMod 2,
    (Y n 1 n ≠ 0 ∨ Z n 1 n ≠ 0) ∧ F n 1 n = 1 := by
  decide

theorem at_seven : ∀ n : ZMod 7, ∃ h : ZMod 7, h^2 = 1 ∧
    (F (n*h^3) 1 0 = 1 ∨ F (n*h^3) 1 0 = 2) := by
  decide

theorem choose_sign :
    ∀ n : ZMod 9, n ≠ 4 → n ≠ 5 → ∃ s : ZMod 9,
      s^2=1 ∧ (s*n=0 ∨ s*n= -1 ∨ s*n=2 ∨ s*n=3) := by decide

theorem at_three : ∀ n : ZMod 9,
    (n= -1 ∨ n=3 → F n 1 0 = -2) ∧ (n=0 ∨ n=2 → F n 1 0 = 1) := by
  decide

variable {R : Type*} [CommRing R]

theorem split_factor {n a b h d : R} (hd : D a b = h*d) :
    A (n*h^3) a b = h*(n*h^2*T a b-d) ∧
    B (n*h^3) a b = h*(n*h^2*L a b-d) ∧
    F (n*h^3) a b = h^3*(n*(Z (n*h^3) a b)^3-(n*h^2*T a b-d)^3) := by
  unfold F A B
  rw [hd]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem split_residue (n a b d : R) :
    n*(Z (n*0^3) a b)^3 - (n*0^2*T a b-d)^3 = n*(-L a b)^3+d^3 := by
  unfold Z
  ring

def z (j a c l : R) := j*D a (l*c)-3*a*c+3*l*c^2
def r (j a c l : R) := j*T a (l*c)-3*a*c
def inert (j a c l : R) :=
    j*(z j a c l)^3 +
    3*c*(a*j+c)*((z j a c l)^2+z j a c l*r j a c l+(r j a c l)^2)

theorem inert_factors (j a c l : R) :
    Z (1+l*j) a (l*c) = l*z j a c l ∧
    A (1+l*j) a (l*c) = l*r j a c l ∧
    Y (1+l*j) a (l*c) = l*(j*D a (l*c)+3*a*c) ∧
    B (1+l*j) a (l*c) = l*(j*L a (l*c)+3*a*c-3*l*c^2) ∧
    z j a c l - r j a c l = l*(3*c*(a*j+c)) := by
  unfold Z A Y B z r D L T s t
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem inert_factor (j a c l : R) :
    F (1+l*j) a (l*c) = l^4*inert j a c l := by
  obtain ⟨hz,hr,_,_,he⟩ := inert_factors j a c l
  unfold F inert
  rw [hz,hr]
  linear_combination
    l^3*((z j a c l)^2+z j a c l*r j a c l+(r j a c l)^2)*he

theorem inert_residue (j a l : R) :
    z j a 0 l = j*a^2 ∧ r j a 0 l = j*a^2 ∧ inert j a 0 l = j^4*a^6 := by
  unfold inert z r D T s t
  refine ⟨?_,?_,?_⟩ <;> ring

#print axioms at_two
#print axioms at_three
#print axioms choose_sign
#print axioms at_seven
#print axioms split_factor
#print axioms split_residue
#print axioms inert_factors
#print axioms inert_factor
#print axioms inert_residue
end ThreeCubesResearch.ICN.Sextic

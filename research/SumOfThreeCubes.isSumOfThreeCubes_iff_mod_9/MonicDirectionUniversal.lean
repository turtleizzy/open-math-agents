import Mathlib

/-! Symbolic non-axis monic ruling and the two compatible small-place cube
classes used in the universal congruence closure theorem. -/
namespace ThreeCubesResearch.MonicDirectionUniversal

variable {S : Type*} [CommRing S]

def f (x y z : S) : S := x^3+y^3+z^3
def bval (B x y z : S) : S := B^2*(x+y)+z
def aval (B x y z : S) : S := B*(x^2-y^2)+z^2
def qval (B x y z : S) : S := 4*aval B x y z-3*(bval B x y z)^2

theorem monic_line (B x y z s : S) :
    f (x+B*s) (y-B*s) (z+s)-f x y z =
      s*(s^2+3*bval B x y z*s+3*aval B x y z) := by
  unfold f bval aval
  ring

theorem axis_difference (B x y z : S) :
    qval B x y z-z^2 =
      B*(4*(x^2-y^2)-6*B*(x+y)*z-3*B^3*(x+y)^2) := by
  unfold qval aval bval
  ring

theorem inverse_midpoint (B x y z : S) :
    let d := bval B x y z
    aval B (2*x-3*B*d) (2*y+3*B*d) (2*z-3*d)=qval B x y z := by
  unfold qval bval aval
  ring

def x1 (B l : S) := -3*B*(2*B^2*l+B+l^2)
def x2 (B l : S) := -(6*B^3+3*B*l-1)
def y1 (B l : S) := 6*B^3*l+3*B^2+3*B*l^2+2*l
def y2 (B l : S) := 6*B^3+3*B*l+1
def z1 (B l : S) := -2*(3*B^2*l+B+l^2)
def z2 (B l : S) := -2*(3*B^2+l)

theorem ruling (B l t u : S) :
    let a := u
    let b := u+2*l*t
    let c := l*u+(l^2+B)*t
    let d := bval B a b c
    aval B a b c=(l*u+(l^2-B)*t)^2 ∧
      x1 B l*t+x2 B l*u=a-3*B*d ∧ y1 B l*t+y2 B l*u=b+3*B*d ∧
        z1 B l*t+z2 B l*u=c-3*d := by
  dsimp [aval,bval,x1,x2,y1,y2,z1,z2]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem minors (B l : S) :
    x1 B l*y2 B l-x2 B l*y1 B l= -2*(3*B^2+l) ∧
    x1 B l*z2 B l-x2 B l*z1 B l= 2*(3*B^4+3*B^2*l+B+l^2) ∧
    y1 B l*z2 B l-y2 B l*z1 B l= -2*(3*B^4+3*B^2*l-B+l^2) := by
  dsimp [x1,x2,y1,y2,z1,z2]
  exact ⟨by ring,by ring,by ring⟩

theorem first_row_resultant (B l : S) :
    -3*B*(x1 B l)+(3*B*l+1)*x2 B l=3*B^3+1 := by
  dsimp [x1,x2]
  ring

theorem opposite_branch (B C : S) :
    let A := 4*(1-B)-3*(B^2-1)^2
    let D := -6*B^2*(B^2-1)*C
    let E := (4*B-3*B^4)*C^2
    D^2-4*A*E=16*B*C^2*(B-1)*(3*B^2-3*B+1) ∧
      ∀ y : S, qval B C y (-y)=A*y^2+D*y+E := by
  dsimp [qval,aval,bval]
  exact ⟨by ring,fun _ => by ring⟩

def sign_classes (n : ZMod 9) (m : ZMod 7) (C : ℤ) : Prop :=
  (∃ a ∈ ([-1,0,1] : List (ZMod 9)), ∃ b ∈ ([-1,1] : List (ZMod 9)),
    (C:ZMod 9)^3+a^3+b^3=n) ∧
  (∃ a ∈ ([-1,0,1] : List (ZMod 7)), ∃ b ∈ ([-1,1] : List (ZMod 7)),
    (C:ZMod 7)^3+a^3+b^3=m)

instance (n : ZMod 9) (m : ZMod 7) (C : ℤ) : Decidable (sign_classes n m C) := by
  unfold sign_classes
  infer_instance

theorem four_first_coordinates : ∀ n : ZMod 9, n≠4 → n≠5 → ∀ m : ZMod 7,
    ∃ C ∈ ([1,5,11,55]:List ℤ), sign_classes n m C := by decide +kernel

#print axioms monic_line
#print axioms axis_difference
#print axioms inverse_midpoint
#print axioms ruling
#print axioms minors
#print axioms first_row_resultant
#print axioms opposite_branch
#print axioms four_first_coordinates

end ThreeCubesResearch.MonicDirectionUniversal

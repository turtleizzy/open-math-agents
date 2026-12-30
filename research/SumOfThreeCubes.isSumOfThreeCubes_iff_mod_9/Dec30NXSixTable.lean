import Dec30NXSixPrimitive

/-! At most two Pell steps produce three cubes modulo nine. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

set_option maxHeartbeats 7000000
set_option maxRecDepth 18000

namespace Toric.Six

def A (x y : ℤ) := (x+2*y)^2
def B (y : ℤ) := -2*y^2
def C (x y : ℤ) := -4*(x+2*y)*y
def D (x y : ℤ) := 2*(x+2*y)*y

abbrev good (x y : ZMod 27) : Prop :=
  3*((x+2*y)^2-1)=0 ∧ 3*(-2*y^2-1)=0 ∧ 3*(-4*(x+2*y)*y-1)=0

set_option synthInstance.maxHeartbeats 600000 in
set_option synthInstance.maxSize 8192 in
theorem table : ∀ x y : ZMod 27, x^2-6*y^2=12 → good x y ∨
    good (5*x+12*y) (2*x+5*y) ∨ good (49*x+120*y) (20*x+49*y) := by
  decide +kernel

variable {w x y : ℤ}

theorem Pair.row (h : Pair w x y) : Row (3*w) (A x y) (B y) (C x y) (D x y) := by
  constructor
  · have e := h.e
    unfold N at e
    unfold A B C
    linear_combination e
  unfold A B C D
  ring

theorem Pair.align (h : Pair w x y) (i : w%9=4) :
    ∃ f g : ℤ, Pair w f g ∧ good f g := by
  have e := h.e
  unfold N at e
  have n : (3*w:ℤ) ≡ 12 [ZMOD 27] := by unfold Int.ModEq;norm_num;omega
  have q := (ZMod.intCast_eq_intCast_iff _ _ _).mpr n
  rw [←e] at q
  push_cast at q
  rcases table x y q with v|v|v
  · exact ⟨x,y,h,v⟩
  · exact ⟨_,_,h.next,by unfold X Y;push_cast;exact v⟩
  refine ⟨_,_,h.next.next,?_⟩
  rw [show X (X x y) (Y x y)=49*x+120*y by unfold X Y;ring,
    show Y (X x y) (Y x y)=20*x+49*y by unfold X Y;ring]
  push_cast
  exact v

theorem residues (h : good x y) :
    9∣A x y-1 ∧ 9∣B y-1 ∧ 9∣C x y-1 := by
  have l {m : ℤ} (v : ((3*(m-1):ℤ):ZMod 27)=0) : 9∣m-1 := by
    have a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp v
    norm_num at a
    omega
  exact ⟨l (by unfold A;push_cast;exact h.1),
    l (by unfold B;push_cast;exact h.2.1),l (by unfold C;push_cast;exact h.2.2)⟩

#print axioms table
#print axioms Pair.row
#print axioms Pair.align
#print axioms residues
end Toric.Six

end ThreeCubesResearch.NX

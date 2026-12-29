import Dec29FXRecGrowth
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs

/-! Reduction of the exchange modulo three. Injectivity when the
coefficient is a unit, and injectivity on the orbit of a pair of
units when the constant term is zero. -/

namespace ThreeCubesResearch.FX.Rec

abbrev F3 := ZMod 3

theorem Coef.ext {R : Type*} {b d : Coef R} (h : b.r=d.r) (e : b.c=d.c) :
    b=d := by cases b; cases d; simp_all

theorem Point.ext {R : Type*} {P Q : Point R} (h : P.x=Q.x)
    (e : P.y=Q.y) (g : P.l=Q.l) : P=Q := by cases P; cases Q; simp_all

instance : Finite (Coef F3) :=
  Finite.of_injective (fun b => (b.r,b.c)) fun _ _ f =>
    Coef.ext (congrArg Prod.fst f) (congrArg Prod.snd f)

instance : Finite (Point F3) :=
  Finite.of_injective (fun P => (P.x,P.y,P.l)) fun _ _ f =>
    Point.ext (congrArg Prod.fst f) (congrArg (fun p => p.2.1) f) (congrArg (fun p => p.2.2) f)

def Coef.red (b : Coef ℤ) : Coef F3 := ⟨b.r,b.c⟩
def Point.red (P : Point ℤ) : Point F3 := ⟨P.x,P.y,P.l⟩

theorem Coef.red_on {b : Coef ℤ} {P : Point ℤ} (e : b.On P) :
    b.red.On P.red := by
  unfold Coef.On at *
  simpa [red,Point.red] using congrArg (Int.castRingHom F3) e

theorem Coef.red_next (b : Coef ℤ) : b.next.red=b.red.next := by
  simp [next,red]

theorem Coef.red_step (b : Coef ℤ) (P : Point ℤ) :
    (b.step P).red=b.red.step P.red := by
  simp [step,red,Point.red]

variable {b d : Coef F3} {P Q : Point F3}

def Active (b : Coef F3) : Prop := b.r ≠ 0 ∧ b.c ≠ 0

theorem Active.next (h : Active b) : Active b.next := by
  have p := mul_ne_zero (neg_ne_zero.mpr h.1) h.2
  exact ⟨p,mul_ne_zero p h.2⟩

theorem Active.back (h : Active b) (e : b.next=d.next) : b=d := by
  have a := congrArg Coef.r e
  have k : b.next.r*b.c=d.next.r*d.c := congrArg Coef.c e
  rw [←a] at k
  have j := mul_left_cancel₀ h.next.1 k
  change -b.r*b.c= -d.r*d.c at a
  rw [←j] at a
  exact Coef.ext (neg_injective (mul_right_cancel₀ h.2 a)) j

theorem same_l (p : b.On P) (q : b.On Q) (x : P.x ≠ 0) (y : P.y ≠ 0)
    (a : P.x=Q.x) (d : P.y=Q.y) : P=Q := by
  unfold Coef.On at p q
  rw [←a,←d] at q
  exact Point.ext a d (mul_right_cancel₀ x (mul_right_cancel₀ y (p.symm.trans q)))

theorem same_input (p : b.On P) (q : b.On Q) (s : b.step P=b.step Q)
    (h : Active b ∨ (b.c=0 ∧ P.x ≠ 0 ∧ P.y ≠ 0)) : P=Q := by
  have d : P.y=Q.y := congrArg Point.x s
  rcases h with h|⟨z,x,y⟩
  · have k := Coef.recover_x p
    rw [s,d,Coef.recover_x q] at k
    have a : P.x=Q.x := (mul_left_cancel₀ h.next.1 (add_left_cancel k)).symm
    have m := Coef.recover_l p
    rw [s,a,d,Coef.recover_l q] at m
    exact Point.ext a d (mul_right_cancel₀ h.2 (sub_right_injective m).symm)
  · have k := Coef.exchange p
    have v : (b.step P).y ≠ 0 := by
      intro l
      rw [l,mul_zero,z,sub_zero] at k
      exact pow_ne_zero 3 y k.symm
    have a := Coef.exchange q
    rw [←s,←d] at a
    exact same_l p q x y (mul_right_cancel₀ v (k.trans a.symm)) d

#print axioms Active.back
#print axioms Coef.red_on
#print axioms same_l
#print axioms same_input

end ThreeCubesResearch.FX.Rec

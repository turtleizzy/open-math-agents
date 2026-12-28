import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Int

/-! The trace norm with prescribed square class and its quintic chart. -/

namespace ThreeCubesResearch.Dec27GE.Quintic

theorem trace_form (s E d I : ℚ) (h : E+d=2*s) :
    9*(((3*E-5*d)/6)^3+(2*d/3-I)^3+(2*d/3+I)^3)-s^3=
      E*(E-3*d)^2+36*d*I^2 := by
  rw [show s=(E+d)/2 by linear_combination -h/2]
  ring

theorem chord (s A r c k : ℚ) :
    A*((6*s-A)^2+27*(r*A+c)^2)-4*k =
      (1+27*r^2)*A^3+(54*r*c-12*s)*A^2+(36*s^2+27*c^2)*A-4*k := by ring

variable {R : Type*} [CommRing R]

def P (A C : R) : R := 2*A^2+C^2
def L (A B C : R) : R := (2*C-B)*A^2+B^3+6*B^2*C+4*C^3
def N (A B C : R) : R := 3*A*P A C*(A^2-B^2)
def D (A B C : R) : R := P B C*L A B C
def H (A B C : R) : R :=
  (4*B+C)*A^4+2*B*(6*B^2-B*C+5*C^2)*A^2+B*C*(B^3+6*B^2*C+4*C^3)
def X (A B C : R) : R := A*P B C*(3*P A C+5*P B C)
def Y (A B C : R) : R := -4*A*P B C^2-H A B C
def Z (A B C : R) : R := -4*A*P B C^2+H A B C

theorem cancel (A B C : R) :
    C*H A B C=B*P A C*L A B C+A^2*(A^2-B^2)*P B C := by
  unfold H P L
  ring

set_option maxHeartbeats 1600000 in
theorem sum (A B C : R) :
    X A B C^3+Y A B C^3+Z A B C^3=8*N A B C*D A B C^2 := by
  unfold X Y Z H N D P L
  ring

theorem square (A B C : R) :
    let x := X A B C
    let y := Y A B C
    let z := Z A B C
    (-3)*(x^3+y^3+z^3)*(x+y+z)*(y+z)*(8*x+5*(y+z)) =
      (288*A^2*(A^2-B^2)*P A C*P B C^3*L A B C)^2 := by
  dsimp
  rw [sum,show X A B C+Y A B C+Z A B C=6*A*(A^2-B^2)*P B C by
    unfold X Y Z P;ring,
    show 8*X A B C+5*(Y A B C+Z A B C)=24*A*P B C*P A C by unfold X Y Z;ring,
    show Y A B C+Z A B C= -8*A*P B C^2 by unfold Y Z; ring]
  unfold N D
  ring

theorem lift {A B C m n : ℤ} (hm : m≠0)
    (h : 8*N A B C*D A B C^2=n*m^3)
    (hx : m∣X A B C) (hy : m∣Y A B C) (hz : m∣Z A B C) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  obtain ⟨z,hz⟩ := hz
  have e := (sum A B C).trans h
  rw [hx,hy,hz] at e
  refine ⟨x,y,z,mul_left_cancel₀ (pow_ne_zero 3 hm) ?_⟩
  linear_combination e

private theorem cube_mod (x : ℤ) : 3∣x^3-x := by
  have h : ∀ a : ZMod 3, a^3-a=0 := by decide
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast;exact h _)

private theorem cube_nine (x : ℤ) : x^3%9≠2 ∧ x^3%9≠7 := by
  have g : ∀ a : ZMod 9, a^3≠2 ∧ a^3≠7 := by decide
  have aux (r : ℤ) (h : (x:ZMod 9)^3≠r) : x^3%9≠r%9 := by
    intro e
    apply h
    simpa using (ZMod.intCast_eq_intCast_iff (x^3) r 9).mpr e
  exact ⟨aux 2 (by simpa using (g x).1),aux 7 (by simpa using (g x).2)⟩

theorem obstruction {x y z n : ℤ} (h : x^3+y^3+z^3=n)
    (h9 : n%9=2 ∨ n%9=7) :
    ¬ ∃ t : ℤ, t^2= -3*n*(x+y+z)*(y+z)*(8*x+5*(y+z)) := by
  rintro ⟨t,ht⟩
  have hs : ¬3∣x+y+z := by
    have := cube_mod x
    have := cube_mod y
    have := cube_mod z
    omega
  have ha : ¬3∣8*x+5*(y+z) := by omega
  have hp : ¬3∣y+z := by
    rintro ⟨r,hr⟩
    have e : y^3+z^3=9*(3*r^3-r*y*z) := by
      rw [show y^3+z^3=(y+z)^3-3*(y+z)*y*z by ring,hr]
      ring
    have := cube_nine x
    omega
  have prim : Prime (3:ℤ) := Int.prime_three
  have nt : (3:ℤ)∣t := prim.dvd_of_dvd_pow (n:=2) (by
    rw [ht]
    exact ⟨-n*(x+y+z)*(y+z)*(8*x+5*(y+z)),by ring⟩)
  obtain ⟨v,hv⟩ := nt
  have en : (3:ℤ)∣n*(x+y+z)*(y+z)*(8*x+5*(y+z)) := by
    rw [hv] at ht
    refine ⟨-v^2,?_⟩
    linarith
  have e := (prim.dvd_or_dvd en).resolve_right ha
  have f := (prim.dvd_or_dvd e).resolve_right hp
  have g := (prim.dvd_or_dvd f).resolve_right hs
  omega

#print axioms trace_form
#print axioms sum
#print axioms square
#print axioms lift
#print axioms obstruction

end ThreeCubesResearch.Dec27GE.Quintic

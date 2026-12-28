import Mathlib
import MixedResolventChord

/-! An integral model for the mixed chord with unrestricted rational
root gap. We scale the existing MixedResolventChord identities. -/
namespace ThreeCubesResearch.ID.Same
open HardQuadraticSecant (Mark On Aligned)
open MixedResolventChord (A B d D r level)

structure Scale (a u b c j n x y z : ℤ) : Prop where
  bn : b≠0
  cn : c≠0
  r_eq : r j (a*c)=u*b^3
  x_eq : -j-3*u*a^3=b*x
  y_eq : -j-3*a*c+3*u*a^3=b*y
  z_eq : c-3*u*a^2=z
  level_eq : 4*n=u^3*b^6-9*u*a^2*c^2+4*c^3

def first (a b c j : ℤ) : Mark ℤ := ⟨A j (a*c),B j (a*c),b*c*d j (a*c),b*d j (a*c)⟩
def second (a u b c j n : ℤ) : Mark ℤ :=
  ⟨u*(B j (a*c)+b^3*c^3),u*(A j (a*c)+b^3*c^3),-b*c*(u*d j (a*c)+n),b*(u*d j (a*c)-c^3)⟩
def last (x y z : ℤ) : Mark ℤ := ⟨y,x,z,1⟩

variable {a u b c j n x y z : ℤ}

theorem Scale.d_eq (h : Scale a u b c j n x y z) :
    4*d j (a*c)=u^2*b^6+3*a^2*c^2 := by
  have he : 4*d j (a*c)=(r j (a*c))^2+3*a^2*c^2 := by unfold d r;ring
  rw [he,h.r_eq]
  ring

theorem Scale.lev (h : Scale a u b c j n x y z) : level j (a*c) (b*c)=n*b^3 := by
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  have he : 4*D j (a*c)=(r j (a*c))^3-9*r j (a*c)*(a*c)^2 := by unfold D r;ring
  rw [h.r_eq] at he
  unfold level
  linear_combination he-b^3*h.level_eq

def enlarge (b g : ℤ) (P : Mark ℤ) : Mark ℤ :=
  ⟨g*b*P.x,g*b*P.y,g*b*P.z,g*P.den⟩

theorem Scale.first_eq (_h : Scale a u b c j n x y z) :
    enlarge b 1 (first a b c j) =
      enlarge 1 b (MixedResolventChord.input j (a*c) (b*c)) := by
  unfold enlarge first MixedResolventChord.input
  simp only [one_mul,mul_one]

theorem Scale.second_eq (h : Scale a u b c j n x y z) :
    enlarge b (b^2) (second a u b c j n) =
      MixedResolventChord.companion j (a*c) (b*c) := by
  unfold enlarge second MixedResolventChord.companion MixedResolventChord.e
  rw [h.r_eq,h.lev]
  congr 1 <;> ring

theorem Scale.last_eq (h : Scale a u b c j n x y z) :
    enlarge b (b^3*c^3) (last x y z) =
      MixedResolventChord.residual j (a*c) (b*c) := by
  unfold enlarge last MixedResolventChord.residual
  rw [h.r_eq]
  congr 1
  · linear_combination -b^3*c^3*h.y_eq
  · linear_combination -b^3*c^3*h.x_eq
  · linear_combination -b^4*c^3*h.z_eq
  · ring

#print axioms Scale.d_eq
#print axioms Scale.lev
#print axioms Scale.first_eq
#print axioms Scale.second_eq
#print axioms Scale.last_eq

end ThreeCubesResearch.ID.Same

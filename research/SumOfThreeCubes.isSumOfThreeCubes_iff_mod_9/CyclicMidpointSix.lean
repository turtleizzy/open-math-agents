import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ThreeCubesResearch.CyclicMidpointSix

def cubeSum {R : Type*} [CommRing R] (x y z : R) := x^3+y^3+z^3

/-- For V = (1,1,-2), the first parameter difference is v and the
third is 3u+v/2. The last identity clears two from all coordinates. -/
theorem cyclic_endpoints {R : Type*} [CommRing R] (u v : R) :
    cubeSum (u-v) u (u+v)=3*u*(u^2+2*v^2) ∧
    cubeSum u (u+v) (u-v)=3*u*(u^2+2*v^2) ∧
    cubeSum (8*u-v) (8*u+v) (-10*u)=8*(3*u*(u^2+2*v^2)) := by
  unfold cubeSum
  constructor
  · ring
  constructor <;> ring

theorem small_residues : (∀ x : ZMod 5, ∃ u v, u*(u^2+2*v^2)=x) ∧
    (∀ x : ZMod 7, ∃ u v, u*(u^2+2*v^2)=x) := by decide

/-- The six residue classes of a level of exact valuation one force three
equal unit coordinates at three. This is the finite input to the next calculation. -/
theorem aligned : ∀ a b c : ZMod 9, a^3+b^3+c^3=3 ∨ a^3+b^3+c^3=6 →
    ((a.val%3=1 ∧ b.val%3=1 ∧ c.val%3=1) ∨
     (a.val%3=2 ∧ b.val%3=2 ∧ c.val%3=2)) := by decide

theorem hard_six {a b c e h s m : ℤ} (ee : e=1 ∨ e= -1)
    (hr : cubeSum (e+3*a) (e+3*b) (e+3*c)=3*m)
    (sum : 2*(h+s)=(e+3*a)+(e+3*b)+4*(e+3*c))
    (prod : -2*h*s=(e+3*a)^2+(e+3*b)^2-2*(e+3*c)^2) :
    m%9=1 ∨ m%9=8 := by
  have prime : Prime (3:ℤ) := by norm_num
  rcases ee with rfl|rfl <;> unfold cubeSum at hr <;> ring_nf at hr sum prod
  all_goals
    have hp : (3:ℤ) ∣ h*s := by omega
    rcases prime.dvd_mul.mp hp with hd|sd
    · have sd : (3:ℤ)∣s := by omega
      obtain ⟨i,rfl⟩ := hd
      obtain ⟨j,rfl⟩ := sd
      ring_nf at prod
      omega
    · have hd : (3:ℤ)∣h := by omega
      obtain ⟨i,rfl⟩ := hd
      obtain ⟨j,rfl⟩ := sd
      ring_nf at prod
      omega

#print axioms cyclic_endpoints
#print axioms small_residues
#print axioms aligned
#print axioms hard_six

end ThreeCubesResearch.CyclicMidpointSix

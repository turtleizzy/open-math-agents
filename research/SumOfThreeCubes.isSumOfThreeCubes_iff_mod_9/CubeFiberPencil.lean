import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! A pencil of planes obtained from lines on cube-target fibers by changing
the scale on a fixed pair sum. Integer points in it give diagonal Thue
equations, and conversely the stated divisibility and parity recover a point. -/

namespace ThreeCubesResearch.CubeFiberPencil

def plane {R : Type*} [CommRing R] (a b x y z : R) :=
  (a^3+b^3)*x+(b^3-a^3)*y+2*a^2*b*z

theorem thue_of_plane {a b x y z n : ℤ} (ha : a≠0) (hc : IsCoprime a b)
    (h : plane a b x y z=0) (hn : x^3+y^3+z^3=n) :
    ∃ k c m : ℤ, x+y=a^2*k ∧ z=c-b^2*k ∧ x-y=b*m ∧
      a*m=b^2*k-2*c ∧ 4*n=4*c^3+(a^6-b^6)*k^3 := by
  have hd : a^2∣b^3*(x+y) := ⟨-a*(x-y)-2*b*z,by unfold plane at h; linear_combination h⟩
  obtain ⟨k,hk⟩ := (show IsCoprime (a^2) (b^3) from hc.pow_left.pow_right).dvd_of_dvd_mul_left hd
  have hdiv : a*(x-y)=b*(-2*z-b^2*k) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    unfold plane at h
    linear_combination h-b^3*hk
  have da : a∣(-2*z-b^2*k) := hc.dvd_of_dvd_mul_left ⟨x-y,hdiv.symm⟩
  obtain ⟨m,hm⟩ := da
  have diff : x-y=b*m := by apply mul_left_cancel₀ ha; linear_combination hdiv+b*hm
  refine ⟨k,z+b^2*k,m,hk,by ring,diff,by linear_combination -hm,?_⟩
  have id : 4*(x^3+y^3)=(x+y)^3+3*(x+y)*(x-y)^2 := by ring
  rw [hk] at id
  have square := congrArg (fun t : ℤ => t^2) hdiv
  linear_combination -4*hn+id+3*k*square

theorem point_of_thue {a b k c m n : ℤ} (hm : a*m=b^2*k-2*c)
    (parity : 2∣a^2*k+b*m) (hn : 4*n=4*c^3+(a^6-b^6)*k^3) :
    ∃ x y z : ℤ, plane a b x y z=0 ∧ x^3+y^3+z^3=n := by
  obtain ⟨x,hx⟩ := parity
  let y := a^2*k-x
  let z := c-b^2*k
  have hs : x+y=a^2*k := by dsimp [y]; ring
  have hd : x-y=b*m := by dsimp [y]; linear_combination -hx
  refine ⟨x,y,z,?_,?_⟩
  · unfold plane; dsimp [z]
    linear_combination a^3*hd+b^3*hs+a^2*b*hm
  have id : 4*(x^3+y^3)=(x+y)^3+3*(x+y)*(x-y)^2 := by ring
  rw [hs,hd] at id
  have sqn := congrArg (fun t : ℤ => t^2) hm
  apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
  dsimp [z]
  linear_combination id+3*k*b^2*sqn-hn

private theorem table7 : ∀ a b x y z : ZMod 7, plane a b x y z=0 →
    x^3+y^3+z^3=114 → b=0 := by decide +kernel

private theorem table9 : ∀ a b x y z : ZMod 9, plane a b x y z=0 →
    x^3+y^3+z^3=114 → b^3=0 := by decide +kernel

theorem denominator_114 {a b x y z : ℤ} (h : plane a b x y z=0)
    (e : x^3+y^3+z^3=114) : 21∣b := by
  have h7 : (b:ZMod 7)=0 := table7 a b x y z
    (by unfold plane at *; exact_mod_cast congrArg (fun t : ℤ => (t:ZMod 7)) h)
    (by exact_mod_cast congrArg (fun t : ℤ => (t:ZMod 7)) e)
  have h9 : (b:ZMod 9)^3=0 := table9 a b x y z
    (by unfold plane at *; exact_mod_cast congrArg (fun t : ℤ => (t:ZMod 9)) h)
    (by exact_mod_cast congrArg (fun t : ℤ => (t:ZMod 9)) e)
  have p7 := (ZMod.intCast_zmod_eq_zero_iff_dvd b 7).1 h7
  have p9 := (ZMod.intCast_zmod_eq_zero_iff_dvd (b^3) 9).1 (by simpa using h9)
  have p3 := (Int.prime_iff_natAbs_prime.2 (show Nat.Prime 3 by decide) : Prime (3:ℤ)).dvd_of_dvd_pow
    ((show (3:ℤ)∣9 by decide).trans p9)
  exact (show IsCoprime (3:ℤ) 7 from ⟨-2,1,by decide⟩).mul_dvd p3 p7

end ThreeCubesResearch.CubeFiberPencil

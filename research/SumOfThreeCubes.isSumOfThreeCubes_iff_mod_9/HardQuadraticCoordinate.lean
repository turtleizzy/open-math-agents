import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.HardQuadraticCoordinate

def target {R : Type*} [Ring R] (v : R) : R := 11232*v^2+40014*v+23925
def coordinate {R : Type*} [Ring R] (v : R) : R := 27*v^2+114*v+76
def den {R : Type*} [Ring R] (v : R) : R := 81*v^2+117*v+43
def numX {R : Type*} [Ring R] (v : R) : R :=
  -(2187*v^4+12393*v^3+20655*v^2+13578*v+3104)
def numY {R : Type*} [Ring R] (v : R) : R :=
  -(1458*v^3+4941*v^2+4833*v+1457)

theorem identity {R : Type*} [CommRing R] (v : R) :
    numX v^3+numY v^3+(coordinate v*den v)^3=target v*den v^3 := by
  unfold numX numY coordinate den target
  ring

theorem den_pos (v : ℚ) : 0<den v := by
  unfold den
  nlinarith [sq_nonneg (18*v+13)]

theorem hard_residue (v : ℤ) : target v % 9=3 := by
  unfold target
  omega

theorem mixed (v : ℚ) :
    (numX v / den v)^3+(numY v / den v)^3+coordinate v^3=target v := by
  have ne := (den_pos v).ne'
  field_simp [ne]
  linear_combination identity v

def conjugate (v : ℚ) : ℚ := -v-57/16

theorem conjugate_target (v : ℚ) : target (conjugate v)=target v := by
  unfold conjugate target; ring

def otherDen {R : Type*} [Ring R] (v : R) : R := 20736*v^2+117792*v+167473
def otherZ {R : Type*} [Ring R] (v : R) : R := 6912*v^2+20064*v+3211
def otherX {R : Type*} [Ring R] (v : R) : R :=
  -(2187*(-16*v-57)^4+16*12393*(-16*v-57)^3+256*20655*(-16*v-57)^2+
    4096*13578*(-16*v-57)+65536*3104)
def otherY {R : Type*} [Ring R] (v : R) : R :=
  -(16*1458*(-16*v-57)^3+256*4941*(-16*v-57)^2+
    4096*4833*(-16*v-57)+65536*1457)

theorem den_conjugate (v : ℚ) : otherDen v = 256*den (conjugate v) := by
  unfold otherDen den conjugate; ring

theorem z_conjugate (v : ℚ) : otherZ v = 256*coordinate (conjugate v) := by
  unfold otherZ coordinate conjugate; ring

theorem z_diff (v : ℤ) : 256*coordinate v-otherZ v = 285*(32*v+57) := by
  unfold coordinate otherZ; ring

theorem coords_distinct (v : ℤ) : 256*coordinate v≠otherZ v := by
  intro he
  have h := z_diff v
  rw [he,sub_self] at h
  omega

theorem second_mark {R : Type*} [CommRing R] (v : R) :
    otherX v^3+otherY v^3+(otherZ v*otherDen v)^3 =
      256^3*target v*otherDen v^3 := by
  unfold otherX otherY otherZ otherDen target
  ring

theorem bezout (v : ℤ) :
    (73728*v+287488)*den v+(97-288*v)*otherDen v=28606865 := by
  unfold den otherDen; ring

theorem coprime_denominators (k : ℤ) : IsCoprime (den (28606865*k)) (otherDen (28606865*k)) := by
  let v : ℤ := 28606865*k
  have h := bezout v
  have he : den v=43+28606865*(81*28606865*k^2+117*k) := by unfold den v; ring
  have co : IsCoprime (43:ℤ) 28606865 := ⟨-9313863,14,by norm_num⟩
  obtain ⟨a,b,heq⟩ := co
  refine ⟨a+(b-a*(81*28606865*k^2+117*k))*(73728*v+287488),
    (b-a*(81*28606865*k^2+117*k))*(97-288*v), ?_⟩
  change _*den v+_*otherDen v=1
  linear_combination a*he + (b-a*(81*28606865*k^2+117*k))*h + heq

end ThreeCubesResearch.HardQuadraticCoordinate

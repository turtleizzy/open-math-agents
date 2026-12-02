module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A three-cycle of linear plane symmetries satisfies I+T+T²=0.
If one of the other two points is integral, the third numerator is forced. -/
namespace ThreeCubesResearch.RadialDeckObstruction

@[expose] public def cubes {K : Type*} [CommRing K] (a b c : K) := a^3+b^3+c^3
private def mixed {K : Type*} [CommRing K] (d n a b c x y z : K) :=
  a^2*x+b^2*y+c^2*z+d*(a*x^2+b*y^2+c*z^2)+n*d^2

private theorem trace_identity {n d a b c x y z : ℤ} (dn : d≠0)
    (hp : cubes a b c=n*d^3) (hr : cubes x y z=n)
    (ht : cubes (-a-d*x) (-b-d*y) (-c-d*z)=n*d^3) : mixed d n a b c x y z=0 := by
  dsimp [cubes] at hp hr ht
  have h : (3*d)*(mixed d n a b c x y z)=0 := by
    dsimp [mixed]
    linear_combination -hp-d^3*hr-ht
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by decide) dn)

private def two : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) _
private def three : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide) _

private theorem two_rows : ∀ a b c : ZMod 4, cubes a b c=0 →
    ¬(two a=0 ∧ two b=0 ∧ two c=0) → ∀ x y z : ZMod 4, cubes x y z=2 →
      mixed 2 2 a b c x y z≠0 := by decide +kernel

private theorem three_input : ∀ a b c : ZMod 9, cubes a b c=0 →
    ¬(three a=0 ∧ three b=0 ∧ three c=0) →
      (three a)^2+(three b)^2+(three c)^2=2 := by decide +kernel

private theorem three_output : ∀ x y z : ZMod 9, cubes x y z=3 ∨ cubes x y z=6 →
    three x=three y ∧ three y=three z ∧ three z≠0 := by decide +kernel

private theorem prim_cast {p : ℕ} {a b c : ℤ} (h : ¬((p:ℤ)∣a ∧ (p:ℤ)∣b ∧ (p:ℤ)∣c)) :
    ¬((a:ZMod p)=0 ∧ (b:ZMod p)=0 ∧ (c:ZMod p)=0) := fun ⟨ha,hb,hc⟩ =>
  h ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ha,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hb,
     (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc⟩

/-- An integral second point and a trace-zero third point are incompatible
with an exact denominator-two representation when n is 2 modulo 4. -/
public theorem at_two {n a b c x y z : ℤ} (rn : (n:ZMod 4)=2)
    (prim : ¬((2:ℤ)∣a ∧ (2:ℤ)∣b ∧ (2:ℤ)∣c))
    (hp : cubes a b c=n*2^3) (hr : cubes x y z=n) :
    cubes (-a-2*x) (-b-2*y) (-c-2*z)≠n*2^3 := by
  intro ht
  have eq := trace_identity (d:=2) (by decide) hp hr ht
  have pin := congrArg (Int.castRingHom (ZMod 4)) hp
  have pout := congrArg (Int.castRingHom (ZMod 4)) hr
  have out := congrArg (Int.castRingHom (ZMod 4)) eq
  have pre : ¬(two (a:ZMod 4)=0 ∧ two (b:ZMod 4)=0 ∧ two (c:ZMod 4)=0) := by
    simpa only [map_intCast] using prim_cast (p:=2) prim
  apply two_rows (a:ZMod 4) b c _ pre (x:ZMod 4) y z _
  · simpa [mixed,rn,show (2:ZMod 4)^2=0 by decide,show (4:ZMod 4)=0 by decide] using out
  · norm_num [cubes,rn] at pin ⊢
    exact pin.trans (by decide)
  · simpa [cubes,rn] using pout

/-- The same exclusion at denominator three when n is 3 or 6 modulo 9. -/
public theorem at_three {n a b c x y z : ℤ} (rn : (n:ZMod 9)=3 ∨ (n:ZMod 9)=6)
    (prim : ¬((3:ℤ)∣a ∧ (3:ℤ)∣b ∧ (3:ℤ)∣c))
    (hp : cubes a b c=n*3^3) (hr : cubes x y z=n) :
    cubes (-a-3*x) (-b-3*y) (-c-3*z)≠n*3^3 := by
  intro ht
  have eq := trace_identity (d:=3) (by decide) hp hr ht
  have pin := congrArg (Int.castRingHom (ZMod 9)) hp
  have pout := congrArg (Int.castRingHom (ZMod 9)) hr
  have pre : ¬(three (a:ZMod 9)=0 ∧ three (b:ZMod 9)=0 ∧ three (c:ZMod 9)=0) := by
    simpa only [map_intCast] using prim_cast (p:=3) prim
  have input := three_input (a:ZMod 9) b c (by
    norm_num [cubes] at pin ⊢
    simpa [show (27:ZMod 9)=0 by decide] using pin) pre
  have out := three_output (x:ZMod 9) y z (by
    have hout : cubes (x:ZMod 9) y z=(n:ZMod 9) := by simpa [cubes] using pout
    rwa [hout])
  simp only [map_intCast] at input out
  have E := congrArg (Int.castRingHom (ZMod 3)) eq
  have hh : (a:ZMod 3)^2*x+(b:ZMod 3)^2*y+(c:ZMod 3)^2*z=0 := by
    simpa [mixed,show (3:ZMod 3)=0 by decide,show (9:ZMod 3)=0 by decide] using E
  rw [out.1,out.2.1] at hh
  have bad : (2:ZMod 3)*(z:ZMod 3)=0 := by
    linear_combination hh - (z:ZMod 3)*input
  exact out.2.2 ((mul_eq_zero.mp bad).resolve_left (by decide))

end ThreeCubesResearch.RadialDeckObstruction

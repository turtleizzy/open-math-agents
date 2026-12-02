module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The integral plane of fixed coordinate sum on the affine three-cube surface.
The cyclic quotient detects the primitive denominator also at 2 and 3. -/

namespace ThreeCubesResearch.SumPlaneComposition

public def xCoord {R : Type*} [CommRing R] (u v w : R) : R := -(u*v+v*w+w*u)
public def yCoord {R : Type*} [CommRing R] (u v w : R) : R := u^2*v+v^2*w+w^2*u

public theorem sum_product {R : Type*} [CommRing R] (a b c : R) :
    3*((a+b+c)-a)*((a+b+c)-b)*((a+b+c)-c)=(a+b+c)^3-(a^3+b^3+c^3) := by
  ring

public theorem quotient_equation {R : Type*} [CommRing R] (u v w : R) :
    let S := u+v+w
    let h := u*v*w
    let X := xCoord u v w
    let Y := yCoord u v w
    Y^2+S*X*Y+3*h*Y=X^3-6*S*h*X-S^3*h-9*h^2 := by
  dsimp [xCoord,yCoord]
  ring

public theorem tate_equation {K : Type*} [Field K] (u v w : K) (hu : u≠0) :
    let S := u+v+w
    let h := u*v*w
    let X := -h/u
    let Y := h*v/u
    Y^2+S*X*Y+h*Y=X^3 := by
  dsimp
  field_simp
  ring

/-- Equality of the quotient x-coordinate recovers the unordered triple
on a given fiber. This includes triples with repeated coordinates. -/
public theorem recover_triple {K : Type*} [Field K] {u v w U V W : K}
    (hs : u+v+w=U+V+W) (hh : u*v*w=U*V*W) (hx : xCoord u v w=xCoord U V W) :
    ({u,v,w} : Multiset K)={U,V,W} := by
  open Polynomial in
  have hc : (X-C u)*((X-C v)*(X-C w))=(X-C U)*((X-C V)*(X-C W)) := by
    have s := congrArg (Polynomial.C : K →+* Polynomial K) hs
    have h := congrArg (Polynomial.C : K →+* Polynomial K) hh
    have x := congrArg (Polynomial.C : K →+* Polynomial K) hx
    simp only [xCoord,map_add,map_mul,map_neg] at s h x
    linear_combination -X^2*s-X*x-h
  have left := Polynomial.roots_multiset_prod_X_sub_C ({u,v,w} : Multiset K)
  have right := Polynomial.roots_multiset_prod_X_sub_C ({U,V,W} : Multiset K)
  rw [←left,←right]
  simpa using congrArg Polynomial.roots hc

private theorem reduced_x {K : Type*} [Field K] {u v w : K} (s : u+v+w=0)
    (product : u*v*w=0) (prim : ¬(u=0 ∧ v=0 ∧ w=0)) : xCoord u v w≠0 := by
  simp only [mul_eq_zero] at product
  rcases product with (hu | hv) | hw
  · subst u
    simp at s
    have hw : w=-v := by linear_combination s
    subst w
    simpa [xCoord] using fun h => prim ⟨rfl,h,by simp [h]⟩
  · subst v
    simp at s
    have hw : w=-u := by linear_combination s
    subst w
    simpa [xCoord] using fun h => prim ⟨h,rfl,by simp [h]⟩
  · subst w
    simp at s
    have hv : v=-u := by linear_combination s
    subst v
    simpa [xCoord] using fun h => prim ⟨h,by simp [h],rfl⟩

public theorem primitive_quotient {u v w d h S : ℤ} (s : u+v+w=S*d)
    (product : u*v*w=h*d^3) {p : ℕ} (hp : p.Prime) (hd : (p:ℤ)∣d)
    (prim : ¬((p:ℤ)∣u ∧ (p:ℤ)∣v ∧ (p:ℤ)∣w)) : ¬(p:ℤ)∣xCoord u v w := by
  let : Fact p.Prime := ⟨hp⟩
  let red := Int.castRingHom (ZMod p)
  have dz : (d:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  have sum := congrArg red s
  have pr := congrArg red product
  simp only [red,map_add,map_mul,map_pow,Int.coe_castRingHom,dz,mul_zero] at sum pr
  rw [zero_pow (by decide : 3≠0),mul_zero] at pr
  have nz := reduced_x sum pr (fun ⟨a,b,c⟩ => prim
    ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 a,
     (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 b,
     (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 c⟩)
  intro div
  apply nz
  simpa [xCoord] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 div

public theorem quotient_denominator {u v w d h S : ℤ} (dpos : 0<d) (s : u+v+w=S*d)
    (product : u*v*w=h*d^3) (prim : ∀ p : ℕ, p.Prime → (p:ℤ)∣d →
      ¬((p:ℤ)∣u ∧ (p:ℤ)∣v ∧ (p:ℤ)∣w)) :
    (xCoord ((u:ℚ)/d) ((v:ℚ)/d) ((w:ℚ)/d)).den=d.natAbs^2 := by
  have hc : (xCoord u v w).natAbs.Coprime d.natAbs := by
    apply Nat.coprime_of_dvd
    intro p hp hu hd
    have hd' : (p:ℤ)∣d := Int.natAbs_dvd_natAbs.1 (by simpa using hd)
    exact primitive_quotient s product hp hd' (prim p hp hd')
      (Int.natAbs_dvd_natAbs.1 (by simpa using hu))
  have dnon : (d:ℚ)≠0 := by exact_mod_cast (ne_of_gt dpos)
  have frac : xCoord ((u:ℚ)/d) ((v:ℚ)/d) ((w:ℚ)/d) =
      ((xCoord u v w:ℤ):ℚ)/((d^2:ℤ):ℚ) := by
    simp [xCoord]
    field_simp
  rw [frac]
  have eq := Rat.den_div_eq_of_coprime (a:=xCoord u v w) (b:=d^2)
    (by positivity) (by simpa using hc.pow_right 2)
  simpa using congrArg Int.natAbs eq

private theorem divisor_options {a : ℤ} (hd : a∣62) :
    a = -62 ∨ a = -31 ∨ a = -2 ∨ a = -1 ∨ a = 1 ∨ a = 2 ∨ a = 31 ∨ a = 62 := by
  have hi := Int.le_of_dvd (by decide : (0:ℤ)<62) hd
  have lo := Int.le_of_dvd (by decide : (0:ℤ)<62) (neg_dvd.mpr hd)
  have l : -62≤a := by omega
  interval_cases a <;> norm_num at *

public theorem no_sum_four {a b c : ℤ} (s : a+b+c=4) : a^3+b^3+c^3≠250 := by
  intro n
  let u := 4-a
  let v := 4-b
  let w := 4-c
  have h := sum_product a b c
  rw [s,n] at h
  have pr : u*v*w = -62 := by dsimp [u,v,w]; linarith only [h]
  have sum : u+v+w=8 := by dsimp [u,v,w]; omega
  have divides (x y z : ℤ) (e : x*y*z = -62) : x∣62 :=
    ⟨-(y*z),by linear_combination e⟩
  have hu := divisor_options (divides u v w pr)
  have hv := divisor_options (divides v u w (by linear_combination pr))
  have hw := divisor_options (divides w u v (by linear_combination pr))
  omega

/-- Both triples are primitive and have the same total sum. -/
public theorem two_three_witnesses :
    (7:ℤ)^3+(-23)^3+24^3=250*2^3 ∧ (7:ℤ)-23+24=4*2 ∧
    ¬ (2:ℤ)∣7 ∧ (43:ℤ)^3+11^3+(-42)^3=250*3^3 ∧
    (43:ℤ)+11-42=4*3 ∧ ¬ (3:ℤ)∣43 := by decide +kernel

end ThreeCubesResearch.SumPlaneComposition

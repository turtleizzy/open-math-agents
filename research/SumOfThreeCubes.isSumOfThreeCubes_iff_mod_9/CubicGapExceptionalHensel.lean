import CubicGapExceptionalContraction
import PairSumFibers

/-! A full-power p-adic lifting theorem for every good prime divisor of
the exceptional level factor. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalHensel
open Polynomial CubicGapExceptionalContraction

/-- Lift inside a prescribed residue class to the whole p-adic conic. The
modulus may contain the full valuation present in the initial equation. -/
theorem quadratic_lift {p : ℕ} [Fact p.Prime] (A B C a m : ℤ)
    (div : m∣A*a^2+B*a+C) (pm : (p:ℤ)∣m)
    (der : ((2*A*a+B:ℤ):ZMod p)≠0) :
    ∃ x : ℤ_[p], (A:ℤ_[p])*x^2+B*x+C=0 ∧ (m:ℤ_[p])∣x-a := by
  obtain ⟨u,eqn⟩ := div
  let f : ℤ[X] := Polynomial.C (A*m)*X^2+Polynomial.C (2*A*a+B)*X+Polynomial.C u
  let r : ZMod p := -(u:ZMod p)/((2*A*a+B:ℤ):ZMod p)
  let t : ℤ := r.val
  have tr : (t:ZMod p)=r := by simp [t]
  have mm : (m:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr pm
  have fn : ((f.eval t:ℤ):ZMod p)=0 := by
    have de : 2*(A:ZMod p)*a+B≠0 := by simpa using der
    simp [f,tr,mm,r]; field_simp [de]; ring
  have dn : ((f.derivative.eval t:ℤ):ZMod p)≠0 := by
    simpa [f,derivative_add,derivative_C_mul,derivative_X_pow,mm] using der
  obtain ⟨z,hz,_⟩ := PairSumFibers.hensel_simple f t fn dn
  have ev : (A:ℤ_[p])*m*z^2+(2*A*a+B:ℤ)*z+u=0 := by
    simpa [f,Int.cast_add,Int.cast_mul,map_ofNat] using hz
  have ie : ((A:ℤ_[p])*a^2+B*a+C)=(m:ℤ_[p])*u := by exact_mod_cast eqn
  refine ⟨a+m*z,?_,⟨z,by ring⟩⟩
  push_cast at ev
  linear_combination (m:ℤ_[p])*ev+ie

private theorem transform {R : Type*} [CommRing R] (a b c d k s t J w : R) :
    polar a b c d s t (s*J+k*t*w) (t*J+s*w) =
      3*cubic a b c d s t*J^2+2*mixed a b c d k s t*J*w+level a b c d k s t*w^2 := by
  unfold polar cubic mixed level; unfold polar; ring

/-- A local point in the full prescribed kernel class. Lambda remains
arbitrary subject to the displayed unit condition. -/
theorem kernel_lift {p : ℕ} [Fact p.Prime] (a b c d k s t u m : ℤ)
    (mc : m∣level a b c d k s t) (pm : (p:ℤ)∣m)
    (unit : ((6*k*cubic a b c d s t*mixed a b c d k s t*u:ℤ):ZMod p)≠0) :
    let A := cubic a b c d s t
    let B := mixed a b c d k s t
    let C := level a b c d k s t
    ∃ x y : ℤ_[p], (k:ℤ_[p])*polar (a:ℤ_[p]) b c d s t x y=C ∧
      (m:ℤ_[p])∣x-u*(2*B*s-3*A*k*t:ℤ) ∧ (m:ℤ_[p])∣y-u*(2*B*t-3*A*s:ℤ) := by
  let A := cubic a b c d s t
  let B := mixed a b c d k s t
  let C := level a b c d k s t
  let w := -3*A*u
  let j := 2*B*u
  have dv : m∣(3*k*A)*j^2+(2*k*B*w)*j+(k*C*w^2-C) := by
    apply mc.trans
    refine ⟨9*k*A^2*u^2-1,?_⟩
    dsimp [j,w,A,B,C]; ring
  have de : ((2*(3*k*A)*j+2*k*B*w:ℤ):ZMod p)≠0 := by
    convert unit using 2
    congr 1; dsimp [j,w,A,B]; ring
  obtain ⟨J,hJ,vJ⟩ := quadratic_lift (3*k*A) (2*k*B*w) (k*C*w^2-C) j m dv pm de
  have hA : cubic (a:ℤ_[p]) b c d s t=(A:ℤ_[p]) := by simp [A,cubic]
  have hB : mixed (a:ℤ_[p]) b c d k s t=(B:ℤ_[p]) := by simp [B,mixed,polar]
  have hC : level (a:ℤ_[p]) b c d k s t=(C:ℤ_[p]) := by simp [C,level,polar]
  refine ⟨s*J+k*t*(w:ℤ),t*J+s*w,?_,?_,?_⟩
  · rw [transform,hA,hB,hC]
    push_cast at hJ ⊢
    linear_combination hJ
  · obtain ⟨v,eq⟩ := vJ
    refine ⟨s*v,?_⟩
    dsimp [j,w] at eq ⊢; push_cast at eq ⊢
    linear_combination (s:ℤ_[p])*eq
  · obtain ⟨v,eq⟩ := vJ
    refine ⟨t*v,?_⟩
    dsimp [j,w] at eq ⊢; push_cast at eq ⊢
    linear_combination (t:ℤ_[p])*eq

#print axioms quadratic_lift
#print axioms kernel_lift
end ThreeCubesResearch.CubicGapExceptionalHensel

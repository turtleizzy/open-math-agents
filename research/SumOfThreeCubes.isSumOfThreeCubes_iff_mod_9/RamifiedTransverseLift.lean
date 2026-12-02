module

public import RamifiedTransverse
public import RamifiedVerticalLiftNewton
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

namespace ThreeCubesResearch.RamifiedTransverse

private theorem cubic_root (d h U e : ℤ) (he : e=1 ∨ e= -1) (regular : ¬3∣h*d-1)
    (eligible : 9∣d^2*U*e^3-6*h*d*e^2-1) (k : ℕ) :
    ∃ q : ℤ, ¬3∣q ∧ q%2=1 ∧ (3:ℤ)^k∣d^2*U*q^3-6*h*d*q^2-1 := by
  let A := d^2*U
  let v := 2*(A*e^2-4*h*d*e)
  let f (b : ℤ) := v*b+3*(4*(A*e-2*h*d)*b^2+8*A*b^3)
  have mod3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 ((show (3:ℤ)∣9 by decide).trans eligible)
  have R : (h:ZMod 3)*d-1≠0 := by
    intro eq
    apply regular
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1
    push_cast
    exact eq
  have E : (e:ZMod 3)≠0 := by rcases he with rfl|rfl <;> decide
  have H : ∀ A H d e : ZMod 3, H*d-1≠0 → e≠0 → A*e^3-6*H*d*e^2-1=0 →
      2*(A*e^2-4*H*d*e)≠0 := by decide +kernel
  have vunit : ¬3∣v := by
    intro hv
    have M := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 hv
    apply H (A:ZMod 3) h d e R E (by simpa [A] using mod3)
    simpa [v] using M
  obtain ⟨r,hr⟩ := eligible
  have S (b t : ℤ) : ∃ z : ℤ, f (b+t)-f b=t*(v+3*z) := by
    refine ⟨4*(A*e-2*h*d)*(2*b+t)+8*A*(3*b^2+3*b*t+t^2),?_⟩
    unfold f;ring
  obtain ⟨b,i,hi⟩ := RamifiedVerticalLift.lift vunit S (-r) k
  refine ⟨e+6*b,by rcases he with rfl|rfl <;> omega,by rcases he with rfl|rfl <;> omega,-9*i,?_⟩
  dsimp [f,v,A] at hi
  linear_combination hr-9*hi

private theorem choose_trace (d q : ℤ) (hd : ¬3∣d) (hq : ¬3∣q) (k : ℕ) :
    ∃ c : ℤ, c%2=1 ∧ (3:ℤ)^k∣traceVal d q c := by
  let D := d*q^2
  have dc := Int.prime_three.irreducible.coprime_iff_not_dvd.2 hd
  have qc := Int.prime_three.irreducible.coprime_iff_not_dvd.2 hq
  have two : IsCoprime (3:ℤ) 2 := ⟨1,-1,by decide⟩
  have hz : ¬3∣2*D := Int.prime_three.irreducible.coprime_iff_not_dvd.1 (two.mul_right (dc.mul_right qc.pow_right))
  have S (x t : ℤ) : ∃ z : ℤ, (2*D)*(x+t)-(2*D)*x=t*(2*D+3*z) :=
    ⟨0,by ring⟩
  obtain ⟨b,i,hi⟩ := RamifiedVerticalLift.lift hz S (-(1+D)) k
  refine ⟨1+2*b,by omega,-i,?_⟩
  dsimp [D] at hi
  unfold traceVal
  linear_combination -hi

private theorem congruence_identity (d h q c : ℤ) :
    let p := traceVal d q c
    let s := pairSum d q c
    d^2*q^3*(first d (3*h) q p s)-(1+6*h*d*q^2)=
    p*(d^2*q^3*(27*d+18*h-6*s)+p*(p^2-2-6*h*d*q^2)) := by
  let p := traceVal d q c
  let s := pairSum d q c
  have H : d*s*q^2=p^2-1 := by unfold s p pairSum traceVal;ring
  change d^2*q^3*(first d (3*h) q p s)-(1+6*h*d*q^2)=_
  unfold first
  linear_combination (d*s*q^2+p^2-1-6*h*d*q^2)*H

/-- With the third coordinate and d fixed exactly, all qualifying residue
classes of the remaining input parameter can be met to arbitrary precision. -/
public theorem prescribed_direction (d h u0 e : ℤ) (hd : ¬3∣d) (he : e=1 ∨ e= -1)
    (regular : ¬3∣h*d-1) (eligible : 9∣d^2*(2*u0-9*d)*e^3-6*h*d*e^2-1) (k : ℕ) :
    ∃ u x y z : ℤ, (3:ℤ)^k∣u-u0 ∧ ¬3∣u ∧ x+y+z=3*h+9*d ∧
      (3*h)^3+3*d*(u^2-9*d*u+81*d^2)=x^3+y^3+z^3 ∧
      27*((3*h)^3+3*d*(u^2-9*d*u+81*d^2))=(u+9*d)^3+(18*d-u)^3+(9*h)^3 := by
  let U := 2*u0-9*d
  obtain ⟨q,hq,qo,ro⟩ := cubic_root d h U e he regular eligible (k+1)
  obtain ⟨c,co,pt⟩ := choose_trace d q hd hq (k+1)
  let p := traceVal d q c
  let s := pairSum d q c
  have three : (3:ℤ)∣3^(k+1) := ⟨3^k,by ring⟩
  obtain ⟨u,x,y,z,hu,un,sm,new,old⟩ := constructs d (3*h) q c hd (dvd_mul_right _ _) hq qo co (three.trans pt)
  have H := congruence_identity d h q c
  change d^2*q^3*(first d (3*h) q p s)-(1+6*h*d*q^2)=_ at H
  have dg : (3:ℤ)^(k+1) ∣ d^2*q^3*(first d (3*h) q p s)-(1+6*h*d*q^2) := H ▸ dvd_mul_of_dvd_left pt _
  have loss : (3:ℤ)^(k+1) ∣ (d^2*q^3)*(2*(u-u0)) := by
    have eq : (d^2*q^3)*(2*(u-u0)) = (d^2*q^3*(first d (3*h) q p s)-(1+6*h*d*q^2))-(d^2*U*q^3-6*h*d*q^2-1) := by
      rw [←hu]
      dsimp [U];ring
    rw [eq]
    exact dvd_sub dg ro
  have dc := Int.prime_three.irreducible.coprime_iff_not_dvd.2 hd
  have qc := Int.prime_three.irreducible.coprime_iff_not_dvd.2 hq
  have C : IsCoprime ((3:ℤ)^(k+1)) (d^2*q^3) := (dc.pow_right.mul_right qc.pow_right).pow_left
  have D : IsCoprime ((3:ℤ)^(k+1)) 2 := (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by decide⟩).pow_left
  have modK := D.dvd_of_dvd_mul_left (C.dvd_of_dvd_mul_left loss)
  have down : (3:ℤ)^k∣3^(k+1) := ⟨3,by ring⟩
  exact ⟨u,x,y,z,down.trans modK,un,sm,new,by convert old using 1 <;> ring⟩

#print axioms prescribed_direction
end ThreeCubesResearch.RamifiedTransverse

module

public import RamifiedVerticalLiftData
import Mathlib.Tactic

namespace ThreeCubesResearch.RamifiedVerticalLift

@[expose] public def row {R : Type*} [CommRing R] (u d b : R) (left : Bool) (s : R) : R :=
  let a := 2*u-9*d
  let j := seed a d
  let g := gain a d j
  let t := 1+3*b
  let m := level g t
  let l := axis a j t
  if left then 3*d*m^2+s*top a d j t m else -3*d*l^2+s*side a d j t m

private theorem row_cast (n : ℕ) (u d b s : ℤ) (left : Bool) :
    ((row u d b left s : ℤ) : ZMod n)=row (u:ZMod n) d b left s := by
  cases left <;> simp [row,seed,gain,level,axis,top,side,base]

private theorem good {u d : ℤ} (hu : ¬3∣u) (hd : ¬3∣d) : ¬3∣u*d :=
  fun h => (Int.prime_three.dvd_mul.1 h).elim hu hd

private theorem good6 {u d : ℤ} (hu : ¬3∣u) (hd : ¬3∣d) :
    2*((u:ZMod 6)*d) ≠ 0 := by
  have eq : (((2*(u*d):ℤ):ZMod 6))=2*((u:ZMod 6)*d) := by push_cast;rfl
  rw [← eq]
  intro h
  have bad := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*(u*d)) 6).1 h
  have := good hu hd
  omega

private theorem good18 {u d : ℤ} (hu : ¬3∣u) (hd : ¬3∣d) :
    6*((u:ZMod 18)*d) ≠ 0 := by
  have eq : (((6*(u*d):ℤ):ZMod 18))=6*((u:ZMod 18)*d) := by push_cast;rfl
  rw [← eq]
  intro h
  have bad := (ZMod.intCast_zmod_eq_zero_iff_dvd (6*(u*d)) 18).1 h
  have := good hu hd
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem integral_table : ∀ u d b : ZMod 6, 2*(u*d) ≠ 0 →
    row u d b true 1=0 ∧ row u d b true (-1)=0 ∧
    row u d b false 1=0 ∧ row u d b false (-1)=0 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem sign_table : ∀ u d : ZMod 18, 6*(u*d) ≠ 0 →
    row u d 0 true 1=0 ∨ row u d 0 true (-1)=0 := by decide +kernel

public theorem sign_exists (u d : ℤ) (hu : ¬3∣u) (hd : ¬3∣d) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ 18∣row u d 0 true s := by
  rcases sign_table u d (good18 hu hd) with h|h
  · refine ⟨1,Or.inl rfl,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 18).1 ?_⟩
    simpa only [row_cast,Int.cast_zero,Int.cast_one] using h
  · refine ⟨-1,Or.inr rfl,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 18).1 ?_⟩
    simpa only [row_cast,Int.cast_zero,Int.cast_neg,Int.cast_one] using h

public theorem integral (u d b : ℤ) (hu : ¬3∣u) (hd : ¬3∣d) (left : Bool)
    {s : ℤ} (hs : s=1 ∨ s= -1) : 6∣row u d b left s := by
  obtain ⟨p,q,r,t⟩ := integral_table u d b (good6 hu hd)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1
  rcases hs with rfl|rfl <;> cases left <;>
    simpa only [row_cast,Int.cast_one,Int.cast_neg] using (by assumption : row (u:ZMod 6) d b _ _ = 0)

/-- The integer W selected by a single fixed sign. -/
@[expose] public def out (u d b s : ℤ) : ℤ := -(row u d b true s / 6)

public theorem representation (u d b s : ℤ) (hu : ¬3∣u) (hd : ¬3∣d) (hs : s=1 ∨ s= -1) :
    ∃ x y z : ℤ, (out u d b s)^3+3*d*(u^2-9*d*u+81*d^2)=x^3+y^3+z^3 := by
  have hn : -s=1 ∨ -s= -1 := by omega
  let A := row u d b true s / 6
  let B := row u d b true (-s) / 6
  let C := row u d b false 1 / 6
  let E := row u d b false (-1) / 6
  have hA : 6*A=row u d b true s := by dsimp [A];have := integral u d b hu hd true hs;omega
  have hB : 6*B=row u d b true (-s) := by dsimp [B];have := integral u d b hu hd true hn;omega
  have hC : 6*C=row u d b false 1 := by dsimp [C];have := integral u d b hu hd false (Or.inl rfl);omega
  have hE : 6*E=row u d b false (-1) := by dsimp [E];have := integral u d b hu hd false (Or.inr rfl);omega
  let a := 2*u-9*d
  let j := seed a d
  let g := gain a d j
  let t := 1+3*b
  let m := level g t
  let l := axis a j t
  let T := top a d j t m
  let R := side a d j t m
  obtain ⟨p,q,r⟩ := relations a d j g t m l T R rfl rfl rfl rfl rfl rfl
  have he := four_identity u d a j m l T R rfl rfl p q r
  change 6*A=3*d*m^2+s*T at hA
  change 6*B=3*d*m^2+-s*T at hB
  change 6*C= -3*d*l^2+1*R at hC
  change 6*E= -3*d*l^2+(-1)*R at hE
  refine ⟨B,C,E,?_⟩
  change (-A)^3 + _ = _
  have hh : (6*A)^3+(6*B)^3+(6*C)^3+(6*E)^3=216*(3*d*(u^2-9*d*u+81*d^2)) := by
    rw [hA,hB,hC,hE]
    rcases hs with rfl|rfl <;> linear_combination he
  nlinarith only [hh]

end ThreeCubesResearch.RamifiedVerticalLift

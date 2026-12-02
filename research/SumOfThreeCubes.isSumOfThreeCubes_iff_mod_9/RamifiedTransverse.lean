module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ThreeCubesResearch.RamifiedTransverse

@[expose] public def param {R : Type*} [CommRing R] (d b : R) : R := 3+2*d+6*b
@[expose] public def traceVal {R : Type*} [CommRing R] (d q c : R) : R := 1+d*q^2*c
@[expose] public def pairSum {R : Type*} [CommRing R] (d q c : R) : R := 2*c+d*q^2*c^2
@[expose] public def first {R : Type*} [CommRing R] (d w q p s : R) : R :=
  p*(27*d+6*w-6*s)+s*q*(s-2*w)
@[expose] public def second {R : Type*} [CommRing R] (d w q p s : R) : R :=
  d*q*(27*d+6*w-6*s)+p*(s-2*w)

public theorem norm (d w q c : ℤ) :
    let p := traceVal d q c
    let s := pairSum d q c
    d*(first d w q p s)^2 - s*(second d w q p s)^2 =
      d*(27*d+6*w-6*s)^2-s*(s-2*w)^2 := by
  let p := traceVal d q c
  let s := pairSum d q c
  have H : p^2-d*s*q^2=1 := by unfold p s traceVal pairSum;ring
  change d*(first d w q p s)^2-s*(second d w q p s)^2=_
  unfold first second
  linear_combination (d*(27*d+6*w-6*s)^2-s*(s-2*w)^2)*H

private theorem residues (d w q c : ℤ) (hw : 3∣w)
    (hq : ¬3∣q) (qo : q%2=1) (co : c%2=1) (pc : 3∣traceVal d q c) :
    let p := traceVal d q c
    let s := pairSum d q c
    let U := first d w q p s
    let V := second d w q p s
    2∣U+9*d ∧ 2∣s+V ∧ 2∣s-V ∧ ¬3∣U := by
  let p := traceVal d q c
  let s := pairSum d q c
  have hq2 : (q:ZMod 2)=1 := by
    have t : q≡1 [ZMOD 2] := qo
    exact_mod_cast (ZMod.intCast_eq_intCast_iff q 1 2).2 t
  have hc2 : (c:ZMod 2)=1 := by
    have t : c≡1 [ZMOD 2] := co
    exact_mod_cast (ZMod.intCast_eq_intCast_iff c 1 2).2 t
  have HH : ∀ (a b : ZMod 2), let P:=traceVal a 1 1; let S:=pairSum a 1 1
    first a b 1 P S+9*a=0 ∧ S+second a b 1 P S=0 ∧ S-second a b 1 P S=0 := by decide +kernel
  have H2 := HH d w
  have HP : (p:ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 pc
  have HW : (w:ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 hw
  have HQ : (q:ZMod 3)≠0 := fun h => hq ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h)
  have H3 : ∀ (a t c : ZMod 3), t≠0 → traceVal a t c=0 → first a 0 t 0 (pairSum a t c)≠0 := by decide +kernel
  have PP : traceVal (d:ZMod 3) q c=0 := by simpa [p,traceVal] using HP
  refine ⟨?_,?_,?_,?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    simpa [first,second,traceVal,pairSum,hq2,hc2] using H2.1
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    simpa [first,second,traceVal,pairSum,hq2,hc2] using H2.2.1
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    simpa [first,second,traceVal,pairSum,hq2,hc2] using H2.2.2
  · intro bad
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 bad
    apply H3 d q c HQ PP
    change ((first d w q p s:ℤ):ZMod 3)=0 at H
    simpa [first,HP,HW,s,pairSum] using H

/-- For any admissible rational-parameter unit, the transverse conic gives
an actual primitive input and three integer outputs with the prescribed w. -/
public theorem constructs (d w q c : ℤ) (_hd : ¬3∣d) (hw : 3∣w)
    (hq : ¬3∣q) (qo : q%2=1) (co : c%2=1) (pc : 3∣traceVal d q c) :
    let p := traceVal d q c
    let s := pairSum d q c
    ∃ u x y z : ℤ, 2*u-9*d=first d w q p s ∧ ¬3∣u ∧ x+y+z=w+9*d ∧
      w^3+3*d*(u^2-9*d*u+81*d^2)=x^3+y^3+z^3 ∧
      27*(w^3+3*d*(u^2-9*d*u+81*d^2))=(u+9*d)^3+(18*d-u)^3+(3*w)^3 := by
  let p := traceVal d q c
  let s := pairSum d q c
  let U := first d w q p s
  let V := second d w q p s
  obtain ⟨hh,hi,hj,hk⟩ := residues d w q c hw hq qo co pc
  change 2∣U+9*d at hh
  change 2∣s+V at hi
  change 2∣s-V at hj
  change ¬3∣U at hk
  obtain ⟨u,hu⟩ := hh
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := hj
  let z := 9*d+w-s
  have hU : U=2*u-9*d := by omega
  have hs : s=x+y := by omega
  have hV : V=x-y := by omega
  have eq := norm d w q c
  change d*U^2-s*V^2=d*(27*d+6*w-6*s)^2-s*(s-2*w)^2 at eq
  rw [hU,hV,hs] at eq
  refine ⟨u,x,y,z,hU.symm,by omega,by dsimp [z];omega,?_,by ring⟩
  unfold z
  rw [hs]
  nlinarith only [eq]

@[expose] public def direction {R : Type*} [CommRing R] (d w b : R) : R :=
  first d w 1 (traceVal d 1 (param d b)) (pairSum d 1 (param d b))

public theorem curve (d w b : ℤ) (hd : ¬3∣d) (hw : 3∣w) :
    ∃ u x y z : ℤ, 2*u-9*d=direction d w b ∧ ¬3∣u ∧ x+y+z=w+9*d ∧
      w^3+3*d*(u^2-9*d*u+81*d^2)=x^3+y^3+z^3 ∧
      27*(w^3+3*d*(u^2-9*d*u+81*d^2))=(u+9*d)^3+(18*d-u)^3+(3*w)^3 := by
  apply constructs d w 1 (param d b) hd hw (by decide) (by decide) (by unfold param;omega)
  have H : (d:ZMod 3)≠0 := fun h => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1
  have eq := (show ∀ d b : ZMod 3, d≠0 → traceVal d 1 (param d b)=0 by decide +kernel) _ (b:ZMod 3) H
  simpa [traceVal,param] using eq

private theorem quartic_large (d w B : ℤ) (hd : d≠0) : ∃ b : ℤ, B < |direction d w b| := by
  by_contra! hh
  let t := 1+|B|
  have t1 : 1≤t := by dsimp [t];have := abs_nonneg B;omega
  have Bt : B<t := by dsimp [t];have := le_abs_self B;omega
  have ds : 1≤d^2 := by have := sq_pos_of_ne_zero hd;omega
  have t4 : t ≤ t^4 := by
    calc
      _ = t^1 := by ring
      _ ≤ _ := pow_le_pow_right₀ t1 (by decide)
  have aux := mul_le_mul_of_nonneg_right ds (le_of_lt (show 0<t^4 by positivity))
  have large : 16*B < 31104*d^2*t^4 := by nlinarith only [t4,aux,Bt,t1]
  have eq : direction d w (4*t)-4*direction d w (3*t)+6*direction d w (2*t)
      -4*direction d w t+direction d w 0=31104*d^2*t^4 := by
    unfold direction first traceVal pairSum param;ring
  have bound (c : ℤ) : -B≤direction d w c ∧ direction d w c≤B := by
    have h := hh c
    have a := le_abs_self (direction d w c)
    have b := neg_abs_le (direction d w c)
    omega
  linarith only [eq,large,(bound (4*t)).2,(bound (3*t)).1,(bound (2*t)).2,(bound t).1,(bound 0).2]

/-- Both d and w are held *exactly* at their prescribed values. -/
public theorem prescribed_pair_and_third (d w B : ℤ) (hd : ¬3∣d) (hw : 3∣w) :
    ∃ u x y z : ℤ, B < |u| ∧ ¬3∣u ∧ x+y+z=w+9*d ∧
      w^3+3*d*(u^2-9*d*u+81*d^2)=x^3+y^3+z^3 ∧
      27*(w^3+3*d*(u^2-9*d*u+81*d^2))=(u+9*d)^3+(18*d-u)^3+(3*w)^3 := by
  obtain ⟨b,hb⟩ := quartic_large d w (2*B+|9*d|) (by rintro rfl;simp at hd)
  obtain ⟨u,x,y,z,hu,uz,sm,new,old⟩ := curve d w b hd hw
  rw [←hu] at hb
  have a := abs_sub (2*u) (9*d)
  rw [abs_mul] at a
  norm_num at a
  rw [abs_mul] at hb
  norm_num at hb
  exact ⟨u,x,y,z,by linarith,uz,sm,new,old⟩

#print axioms prescribed_pair_and_third
end ThreeCubesResearch.RamifiedTransverse

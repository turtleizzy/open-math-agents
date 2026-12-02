module

public import RamifiedVerticalLiftForms
public import RamifiedVerticalLiftNewton
import Mathlib.Tactic

namespace ThreeCubesResearch.RamifiedVerticalLift

private theorem change_out (u d b s : ℤ) (hu : ¬3∣u) (hd : ¬3∣d) (hs : s=1 ∨ s= -1) :
    let a := 2*u-9*d
    let j := seed a d
    let g := gain a d j
    out u d b s - out u d 0 s = 3*function s a d j g b := by
  dsimp only
  let a := 2*u-9*d
  let j := seed a d
  let g := gain a d j
  let t := 1+3*b
  let m := level g t
  let n := level g 1
  let T := top a d j t m
  let U := top a d j 1 n
  have ha : a≠0 := by dsimp [a];omega
  have hT := (relations a d j g t m (axis a j t) T (side a d j t m) rfl rfl rfl rfl rfl rfl).2.1
  have hU := (relations a d j g 1 n (axis a j 1) U (side a d j 1 n) rfl rfl rfl rfl rfl rfl).2.1
  have hW : -6*out u d b s=3*d*m^2+s*T := by
    change -6* -(row u d b true s / 6)=row u d b true s
    have := integral u d b hu hd true hs
    omega
  have hV : -6*out u d 0 s=3*d*n^2+s*U := by
    have eq : row u d 0 true s=3*d*n^2+s*U := by simp [row,n,g,j,a,U]
    rw [←eq]
    unfold out
    have := integral u d 0 hu hd true hs
    omega
  simpa only [function,mul_assoc] using
    difference a d j g b s m n T U _ _ ha rfl (level_difference g b) hT hU hW hV

/-- At every fixed primitive old pair of this type the successful third
coordinates realize each prescribed multiple of three to arbitrary ternary precision. -/
public theorem prescribed (u d w : ℤ) (hu : ¬3∣u) (hd : ¬3∣d) (hw : 3∣w) (k : ℕ) :
    ∃ W x y z : ℤ, (3:ℤ)^k∣w-W ∧ 3∣W ∧
      W^3+3*d*(u^2-9*d*u+81*d^2)=x^3+y^3+z^3 ∧
      27*(W^3+3*d*(u^2-9*d*u+81*d^2))=(u+9*d)^3+(18*d-u)^3+(3*W)^3 := by
  obtain ⟨s,hs,h18⟩ := sign_exists u d hu hd
  let W0 := out u d 0 s
  have three0 : 3∣W0 := by dsimp [W0,out];omega
  let y0 := (w-W0)/3
  have h0 : w-W0=3*y0 := by dsimp [y0];omega
  let a := 2*u-9*d
  let j := seed a d
  let g := gain a d j
  have ha : ¬3∣a := by dsimp [a];omega
  have hv := slope_unit s a d hs ha hd
  obtain ⟨b,i,hi⟩ := lift (f:=function s a d j g) hv (function_slope s a d j g) y0 k
  let W := out u d b s
  obtain ⟨x,y,z,hh⟩ := representation u d b s hu hd hs
  have hW : W-W0=3*function s a d j g b := change_out u d b s hu hd hs
  refine ⟨W,x,y,z,⟨3*i,?_⟩,?_,hh,by ring⟩
  · linear_combination h0 - hW + 3*hi
  · omega

/-- One prescribed ternary neighbourhood contains actual successful integers
of unbounded magnitude, with the two old numerators held exactly fixed. -/
public theorem prescribed_unbounded (u d w B : ℤ) (hu : ¬3∣u) (hd : ¬3∣d) (hw : 3∣w) (k : ℕ) :
    ∃ W x y z : ℤ, B < |W| ∧ (3:ℤ)^k∣w-W ∧ 3∣W ∧
      W^3+3*d*(u^2-9*d*u+81*d^2)=x^3+y^3+z^3 ∧
      27*(W^3+3*d*(u^2-9*d*u+81*d^2))=(u+9*d)^3+(18*d-u)^3+(3*W)^3 := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (B+|w|) (by decide : (1:ℤ)<3)
  let q := (3:ℤ)^(k+r+1)
  have hp : 0<(3:ℤ)^r := by positivity
  have hq : B+|w|<q := by
    have le : (3:ℤ)^r ≤ 3^(k+r+1) := pow_le_pow_right₀ (by decide) (by omega)
    exact lt_of_lt_of_le hr le
  have qpos : 0<q := by dsimp [q];positivity
  have qq : (3:ℤ)∣q := by exact ⟨3^(k+r),by dsimp [q];ring⟩
  have wk : 3∣w+q := dvd_add hw qq
  obtain ⟨W,x,y,z,⟨i,hi⟩,w3,h1,h2⟩ := prescribed u d (w+q) hu hd wk (k+r+1+1)
  have hs : w+q-W=(3*q)*i := by simpa only [pow_succ (3:ℤ) (k+r+1),mul_comm q 3,q] using hi
  refine ⟨W,x,y,z,?_,⟨3^(r+1)*(3*i-1),?_⟩,w3,h1,h2⟩
  · have lo := neg_abs_le w
    have up := le_abs_self w
    by_cases h : i≤0
    · have a := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (show 0<3*q by positivity)) h
      have := le_abs_self W
      omega
    · have one : (1 : ℤ) ≤ i := by omega
      have hg := mul_le_mul_of_nonneg_left one (show (0 : ℤ) ≤ 3*q by positivity)
      rw [mul_one] at hg
      have := neg_abs_le W
      omega
  · have qeq : q=3^k*3^(r+1) := by dsimp [q];rw [←pow_add];congr 1
    rw [←mul_assoc,←qeq]
    linear_combination hs

#print axioms prescribed
#print axioms prescribed_unbounded
end ThreeCubesResearch.RamifiedVerticalLift

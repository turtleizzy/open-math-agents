import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic

/-! Algebra and residue counts for the quadratic mirror of a monic three-cubes line. -/
namespace ThreeCubesResearch.MonicLineMirror

def level {R : Type*} [CommRing R] (r v t : R) : R :=
  t^3 - 6*r*v*t + 3*r*v*(r+v)

theorem terminal {R : Type*} [CommRing R] (r v t : R) :
    (t-r)^3 + (t-v)^3 + (r+v-t)^3 = level r v t := by unfold level; ring

theorem root_to_mirror {R : Type*} [CommRing R] (c t : R) :
    (t^3-3*c*t)^2-4*c^3=(t^2-4*c)*(t^2-c)^2 := by ring

theorem eta_cube_identity {R : Type*} [CommRing R] (a b : R) :
    (a+b)^3 - 3*(a*b)*(a+b) = a^3+b^3 := by ring

theorem cube_in_quadratic {R : Type*} [CommRing R] (a b : R) :
    a^3-b^3=(a-b)*((a+b)^2-a*b) := by ring

theorem interval_bound {r v n : ℤ} (hr : 0<r) (hv : 0<v)
    (h : (n-3*r*v*(r+v))^2 < 32*(r*v)^3) : r*v*(r+v)<6*n := by
  let a := r*v
  let s := r+v
  have ha : 0<a := mul_pos hr hv
  have hs : 0<s := by dsimp [s]; omega
  have h0 : 4*a≤s^2 := by dsimp [a,s]; nlinarith [sq_nonneg (r-v)]
  have h1 : 32*a^3≤8*(a*s)^2 := by
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h0)]
  change (n-3*r*v*(r+v))^2 < 32*(r*v)^3 at h
  have h2 : (n-3*a*s)^2<8*(a*s)^2 := by
    dsimp [a,s] at h1 ⊢; nlinarith only [h,h1]
  by_contra! hz
  have hg : 0 ≤ a*s-6*n := by change 0≤r*v*(r+v)-6*n; omega
  have hp := mul_pos ha hs
  nlinarith [mul_nonneg hg (show 0≤35*(a*s)-6*n by nlinarith only [hp,hg]),
    sq_nonneg (a*s)]

theorem dyadic_fraction :
    ((List.range 4).flatMap (fun x => (List.range 4).flatMap (fun y =>
      (List.range 4).filter (fun z => (x^3+y^3+z^3)%4 ≠ 0)))).length=44 := by decide

theorem triadic_fraction :
    ((List.range 3).flatMap (fun x => (List.range 3).flatMap (fun y =>
      (List.range 3).filter (fun z =>
        ((x^3+y^3+z^3)%9=3) ∨ ((x^3+y^3+z^3)%9=6))))).length=2 := by decide

theorem eta_residue {x c : ZMod 9} (hc : c=2 ∨ c=5 ∨ c=8) (hx : x^2 = -c^3) :
    x=1 ∨ x= -1 := by
  revert hc hx; revert c x; decide

theorem real_control : level (-1:ℤ) (-1) 6=174 ∧
    90=(3:ℤ)^3+3*3*7 ∧ 34=3*(3:ℤ)^2+7 := by decide

theorem mixed_control : level (2:ℤ) 5 (-9)=21 := by decide

def passes21 (r v t : ℤ) : Bool :=
  decide ((21-3*r*v*(r+v))^2<32*(r*v)^3 ∧ level r v t=21)

theorem finite21 :
    (List.range 12).all (fun r => (List.range 12).all (fun v =>
      (List.range 65).all (fun t => !passes21 r v ((t:ℤ)-32))))=true := by
  decide +kernel

theorem positive_pair {r v n : ℤ} (hn : 0<n)
    (h : (n-3*r*v*(r+v))^2<32*(r*v)^3) : 0<r ∧ 0<v := by
  have hc : 0 < r*v := by
    by_contra! hrv
    have h3 : (r*v)^3 ≤ 0 := by
      simpa [pow_succ] using mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (r*v)) hrv
    nlinarith [sq_nonneg (n-3*r*v*(r+v))]
  rcases (mul_pos_iff.mp hc) with hh | hh
  · exact hh
  · have hs : r+v<0 := by omega
    have hrv := mul_neg_of_pos_of_neg hc hs
    have hnn := mul_nonneg (sq_nonneg (r*v)) (sq_nonneg (r-v))
    have hns := mul_nonpos_of_nonneg_of_nonpos hn.le hrv.le
    nlinarith [sq_nonneg n]

theorem no_imaginary_21 (r v t : ℤ) (hn : level r v t=21) :
    0 ≤ (21-3*r*v*(r+v))^2-32*(r*v)^3 := by
  by_contra! hh
  have h : (21-3*r*v*(r+v))^2<32*(r*v)^3 := by omega
  obtain ⟨hr,hv⟩ := positive_pair (by decide : (0:ℤ)<21) h
  have hb := interval_bound hr hv h
  have rv2 : r^2 ≤ r*v*(r+v) := by
    have := mul_nonneg (show 0≤v-1 by omega) (sq_nonneg r)
    nlinarith [mul_nonneg hr.le (sq_nonneg v)]
  have vr2 : v^2 ≤ r*v*(r+v) := by
    have := mul_nonneg (show 0≤r-1 by omega) (sq_nonneg v)
    nlinarith [mul_nonneg hv.le (sq_nonneg r)]
  have rlt : r<12 := by by_contra! h; nlinarith [mul_self_le_mul_self (by decide : (0:ℤ)≤12) h]
  have vlt : v<12 := by by_contra! h; nlinarith [mul_self_le_mul_self (by decide : (0:ℤ)≤12) h]
  have ht : t^3-3*(2*r*v)*t=21-3*r*v*(r+v) := by unfold level at hn;linear_combination hn
  have hm := root_to_mirror (2*r*v) t
  rw [ht] at hm
  have hp : (t^2-4*(2*r*v))*(t^2-2*r*v)^2<0 := by nlinarith only [h,hm]
  have hts : t^2 < 8*r*v := by
    by_contra! h0
    have : 0 ≤ t^2-4*(2*r*v) := by linarith only [h0]
    linarith only [hp,mul_nonneg this (sq_nonneg (t^2-2*r*v))]
  have hbv := mul_le_mul (show r≤11 by omega) (show v≤11 by omega) hv.le (by decide : (0:ℤ)≤11)
  have htl : -32≤t := by by_contra! hh; nlinarith [mul_self_le_mul_self (by decide : (0:ℤ)≤32) (show 32≤ -t by omega)]
  have htu : t≤32 := by by_contra! hh; nlinarith [mul_self_le_mul_self (by decide : (0:ℤ)≤32) (show 32≤t by omega)]
  have q := finite21
  rw [List.all_eq_true] at q
  have qv := q r.toNat (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at qv
  have qt := qv v.toNat (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at qt
  have q0 := qt (t+32).toNat (List.mem_range.mpr (by omega))
  have hr0 : (r.toNat:ℤ)=r := by omega
  have hv0 : (v.toNat:ℤ)=v := by omega
  have ht0 : ((t+32).toNat:ℤ)-32=t := by omega
  rw [hr0,hv0,ht0] at q0
  simp [passes21,h,hn] at q0

end ThreeCubesResearch.MonicLineMirror

#print axioms ThreeCubesResearch.MonicLineMirror.terminal
#print axioms ThreeCubesResearch.MonicLineMirror.root_to_mirror
#print axioms ThreeCubesResearch.MonicLineMirror.eta_cube_identity
#print axioms ThreeCubesResearch.MonicLineMirror.cube_in_quadratic
#print axioms ThreeCubesResearch.MonicLineMirror.interval_bound
#print axioms ThreeCubesResearch.MonicLineMirror.dyadic_fraction
#print axioms ThreeCubesResearch.MonicLineMirror.triadic_fraction
#print axioms ThreeCubesResearch.MonicLineMirror.eta_residue
#print axioms ThreeCubesResearch.MonicLineMirror.real_control
#print axioms ThreeCubesResearch.MonicLineMirror.mixed_control
#print axioms ThreeCubesResearch.MonicLineMirror.finite21

#print axioms ThreeCubesResearch.MonicLineMirror.positive_pair
#print axioms ThreeCubesResearch.MonicLineMirror.no_imaginary_21

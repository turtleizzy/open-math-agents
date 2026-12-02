module

public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The origin-pole divisor of a triple, allowing a cofactor Q. -/
namespace ThreeCubesResearch.RadialThirdDivisor

public theorem origin_divisor (a b p Q W : ℤ) (hab : IsCoprime a b)
    (hap : IsCoprime a p)
    (h : a ∣ p*Q*W*(2*a+b)*(a^3+6*a*b^2+2*b^3)) :
    a ∣ 2*Q*W := by
  obtain ⟨j,hj⟩ := h
  have h' : a ∣ (2*Q*W)*(p*b^4) :=
    ⟨j-p*Q*W*(2*a^3+a^2*b+12*a*b^2+10*b^3),by linear_combination hj⟩
  exact (hap.mul_right hab.pow_right).dvd_of_dvd_mul_right h'

public theorem global_bound (a b g n d S W Q : ℤ) (hab : IsCoprime a b)
    (hn : n=g*b) (hd : d=g*a) (hs : S*W^2=n-d) (hw : a ∣ 2*Q*W) :
    a^2 ∣ 4*Q^2*g ∧ d^2 ∣ 4*Q^2*n^3 := by
  obtain ⟨i,j,bez⟩ := hab
  have hk : IsCoprime a (b-a) := ⟨i+j,j,by linear_combination bez⟩
  obtain ⟨v,hv⟩ := hw
  have hEq : (4*Q^2*g)*(b-a)=S*(2*Q*W)^2 := by
    linear_combination -4*Q^2*(hs+hn-hd)
  have aux : a^2 ∣ (4*Q^2*g)*(b-a) := ⟨S*v^2,by rw [hEq,hv]; ring⟩
  have hh : a^2 ∣ 4*Q^2*g := hk.pow_left.dvd_of_dvd_mul_right aux
  refine ⟨hh,?_⟩
  obtain ⟨k,hk⟩ := hh
  refine ⟨k*b^3,?_⟩
  rw [hn,hd]
  linear_combination g^2*b^3*hk

/-- Reduction of the target and the four-cube Thue restriction to
integer pair-sum and pair-difference data. -/
public theorem thue_restriction (x y z n : ℤ) (hn : x^3+y^3+z^3=n) :
    (x+y)^3+4*z^3=n+3*(n-(x+y)*(x-y)^2) := by
  linear_combination 4*hn

/-- A rational prime occurring exactly once in a value of S³+4z³
must admit a nontrivial zero of the binary form in its residue field. -/
public theorem obstruct_norm (q : ℕ) (S z N : ℤ)
    (h0 : ∀ x y : ZMod q, x^3+4*y^3=0 → x=0 ∧ y=0)
    (hN : (q:ℤ) ∣ N) (hN₂ : ¬(q:ℤ)^2 ∣ N) : S^3+4*z^3≠N := by
  intro h
  have hb : ((S:ZMod q)^3+4*(z:ZMod q)^3)=0 := by
    have hh : (N : ZMod q)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd N q).2 hN
    rw [←h] at hh
    simpa using hh
  obtain ⟨hs,hz⟩ := h0 _ _ hb
  obtain ⟨s,es⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd S q).1 hs
  obtain ⟨t,et⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z q).1 hz
  apply hN₂
  refine ⟨q*(s^3+4*t^3),?_⟩
  rw [←h,es,et]
  ring

private theorem no_root_seven :
    ∀ x y : ZMod 7, x^3+4*y^3=0 → x=0 ∧ y=0 := by decide
private theorem no_root_thirteen :
    ∀ x y : ZMod 13, x^3+4*y^3=0 → x=0 ∧ y=0 := by decide
private theorem no_root_nineteen :
    ∀ x y : ZMod 19, x^3+4*y^3=0 → x=0 ∧ y=0 := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem no_root_thirtyseven :
    ∀ x y : ZMod 37, x^3+4*y^3=0 → x=0 ∧ y=0 := by decide

/-- The four small candidate divisors all fail on one reduced progression. -/
public theorem progression_obstruction (k S z d : ℤ)
    (hd : d=1 ∨ d= -1 ∨ d=2 ∨ d= -2) :
    S^3+4*z^3≠5378773663+36832902561*k+3*d := by
  rcases hd with h|h|h|h <;> subst d
  · apply obstruct_norm 7 _ _ _ no_root_seven <;> norm_num <;> omega
  · apply obstruct_norm 13 _ _ _ no_root_thirteen <;> norm_num <;> omega
  · apply obstruct_norm 19 _ _ _ no_root_nineteen <;> norm_num <;> omega
  · apply obstruct_norm 37 _ _ _ no_root_thirtyseven <;> norm_num <;> omega

public theorem reduced_progression :
    Nat.gcd 5378773663 36832902561=1 ∧ 5378773663%9=1 ∧ 36832902561%9=0 := by
  decide

end ThreeCubesResearch.RadialThirdDivisor

#print axioms ThreeCubesResearch.RadialThirdDivisor.origin_divisor
#print axioms ThreeCubesResearch.RadialThirdDivisor.global_bound
#print axioms ThreeCubesResearch.RadialThirdDivisor.thue_restriction
#print axioms ThreeCubesResearch.RadialThirdDivisor.obstruct_norm
#print axioms ThreeCubesResearch.RadialThirdDivisor.progression_obstruction
#print axioms ThreeCubesResearch.RadialThirdDivisor.reduced_progression

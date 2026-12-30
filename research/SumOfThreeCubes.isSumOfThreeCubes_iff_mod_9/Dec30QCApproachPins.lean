import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The three sets of nine points on the chart with b and d both equal to one. -/
namespace ThreeCubesResearch.QC

namespace Approach

variable {K : Type*} [Field K] {n p c t v : K}

def det (n p c t v : K) : K :=
  9*t^2*v-3*p*n*c*(p^2+6*c*t)-3*n^2*c^4

def numerator (n p c : K) : K := 3*p*n*(1+n*c^3)

def pole (m r : K) : K := (4+5*r)*m^2-(4+10*r+13*r^2)*m+(1-r)^3

theorem det_zero (hi : p*v=1-n*c^3) (hl : 2*p^2+9*c*t=v) (hp : p=0) :
    det n p c t v = 3*c*(27*t^3-n) := by
  subst p
  unfold det
  linear_combination -9*t^2*hl-3*n*c*hi

set_option maxHeartbeats 480000

theorem det_pole (hi : p*v=1-n*c^3) (hl : 2*p^2+9*c*t=v) :
    9*c^2*p^3*det n p c t v = pole (p^3) (n*c^3) := by
  have hj : 9*c^2*det n p c t v=p^3*(4+5*n*c^3)+
      (v^3-4*p^2*v^2-18*p*n*c^3*v-27*(n*c^3)^2) := by
    unfold det
    linear_combination ((9*c*t+v-2*p^2)*v-18*p*n*c^3)*hl+4*p^3*hi
  unfold pole
  linear_combination p^3*hj+
    ((p*v)^2+(p*v)*(1-n*c^3)+(1-n*c^3)^2-4*p^3*(p*v+1-n*c^3)-18*p^3*n*c^3)*hi

theorem det_other (hi : p*v=1-n*c^3) (hl : 2*p^2+9*c*t=v) (hb : n*c^3= -1) :
    9*c^2*p^3*det n p c t v = -(p^3-1)*(p^3+8) := by
  rw [det_pole hi hl,hb]
  unfold pole
  ring

def Pin (n p c t : K) : Prop :=
  (p=0 ∧ n*c^3=1 ∧ 27*t^3=n) ∨ (n*c^3= -1 ∧ (p^3=1 ∨ p^3= -8))

theorem pins [CharZero K] (hn : n ≠ 0) (hi : p*v=1-n*c^3) (hl : 2*p^2+9*c*t=v) :
    det n p c t v=0 ∧ numerator n p c=0 ↔ Pin n p c t := by
  constructor
  · rintro ⟨hj,hz⟩
    unfold numerator at hz
    by_cases hp : p=0
    · have hc : n*c^3=1 := by linear_combination hi-v*hp
      have hcu : c ≠ 0 := by intro h;rw [h] at hc;norm_num at hc
      left
      refine ⟨hp,hc,sub_eq_zero.mp ?_⟩
      rw [det_zero hi hl hp] at hj
      exact (mul_eq_zero.mp hj).resolve_left (mul_ne_zero (by norm_num) hcu)
    have ha : 1+n*c^3=0 :=
      (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hp) hn)
    have hb : n*c^3= -1 := by linear_combination ha
    have he := det_other hi hl hb
    rw [hj,mul_zero] at he
    right
    refine ⟨hb,?_⟩
    rcases mul_eq_zero.mp he.symm with hg|hg
    · exact Or.inl (sub_eq_zero.mp (neg_eq_zero.mp hg))
    exact Or.inr (by linear_combination hg)
  rintro (⟨hp,_,ht⟩|⟨hb,hm⟩)
  · rw [det_zero hi hl hp,ht,sub_self]
    simp [numerator,hp]
  have hcu : c ≠ 0 := by intro h;rw [h] at hb;norm_num at hb
  have hpu : p ≠ 0 := by intro h;rw [h,hb] at hi;norm_num at hi
  have he := det_other hi hl hb
  have hr : -(p^3-1)*(p^3+8)=0 := by rcases hm with h|h <;> rw [h] <;> ring
  rw [hr] at he
  refine ⟨(mul_eq_zero.mp he).resolve_left ?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hcu)) (pow_ne_zero _ hpu)
  simp [numerator,hb]

#print axioms det_zero
#print axioms det_pole
#print axioms det_other
#print axioms pins

end Approach

end ThreeCubesResearch.QC

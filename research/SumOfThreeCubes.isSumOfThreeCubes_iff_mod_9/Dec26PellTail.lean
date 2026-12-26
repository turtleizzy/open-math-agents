import Dec26PellCurve

/-! Coefficient comparison in a monic sextic with cubic polynomial
part at infinity and a quadratic error without a linear term. -/
namespace ThreeCubesResearch.PellReturn
open Polynomial

variable {K : Type*} [Field K] {u v p q : K[X]} {m n : ℕ}

variable [CharZero K]

theorem quadratic_tail {a b c d L N B G : K} (hB : B ≠ 0 ∨ G ≠ 0) (hN : N ≠ 0)
    (e : ∀ t : K, (t^2+a*t+b)^2*(t^2+c*t+d) =
      (t^3+L*t-N)^2+B*t^2+G) :
    B ≠ 0 ∧ N= -2*a^3 ∧ 4*B=3*(a^2-d)^2 ∧ 2*L=3*(d-3*a^2) ∧
      G+N^2=(d-3*a^2)^2*d := by
  have hc : c= -2*a := by
    apply mul_left_cancel₀ (show (120:K) ≠ 0 by norm_num)
    linear_combination -e (-2)+5*e (-1)-10*e 0+10*e 1-5*e 2+e 3
  subst c
  have hl : 2*L= -3*a^2+2*b+d := by
    apply mul_left_cancel₀ (show (24:K) ≠ 0 by norm_num)
    linear_combination -e (-2)+4*e (-1)-6*e 0+4*e 1-e 2
  have hn : N=a*(a^2+b-d) := by
    apply mul_left_cancel₀ (show (24:K) ≠ 0 by norm_num)
    linear_combination -e (-2)+2*e (-1)-2*e 1+e 2
  have h₁ : a*(a^2-d)*(3*a^2+b-d)=0 := by
    apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
    linear_combination e (-1)-e 1+2*N*hl+(4+2*(-3*a^2+2*b+d))*hn
  have h₂ : 4*B+(a^2-d)*(9*a^2+4*b-d)=0 := by
    apply mul_left_cancel₀ (show (6:K) ≠ 0 by norm_num)
    linear_combination e (-2)-16*e (-1)+30*e 0-16*e 1+e 2-6*(2*L-3*a^2+2*b+d)*hl
  have ha : a ≠ 0 := fun e => hN (by rw [hn,e,zero_mul])
  have hd : a^2-d ≠ 0 := by
    intro h
    rw [h,zero_mul,add_zero] at h₂
    rcases hB with hB|hG
    · exact (mul_ne_zero (show (4:K) ≠ 0 by norm_num) hB) h₂
    · apply hG
      rw [←sub_eq_zero.mp h] at hn
      have en : N=a*b := by linear_combination hn
      have ee := e 0
      rw [en] at ee
      linear_combination -ee-b^2*h
  have hb := (mul_eq_zero.mp h₁).resolve_left (mul_ne_zero ha hd)
  have ht : 4*B=3*(a^2-d)^2 := by linear_combination h₂-4*(a^2-d)*hb
  refine ⟨?_,?_,ht,?_,?_⟩
  · intro he
    rw [he,mul_zero] at ht
    exact (mul_ne_zero (by norm_num : (3:K) ≠ 0) (pow_ne_zero _ hd)) ht.symm
  · linear_combination hn+a*hb
  · linear_combination hl+2*hb
  · linear_combination -e 0+d*(b+d-3*a^2)*hb

end ThreeCubesResearch.PellReturn

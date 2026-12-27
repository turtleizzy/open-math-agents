import Dec27CRDirections

/-! A direction change on a sextic zero face is a one-sided tangent.
Swapping two ordinary coordinates gives symmetric polar values instead. -/

namespace ThreeCubesResearch.CubicReturn
open Polynomial

variable {K : Type*} [Field K] {u v : V K}

theorem pair_form (i j : ℕ) (a b : V K) :
    form (fun k => C (a k) * X^i + C (b k) * X^j) =
    C (form a) * X^(i*3) + C (3*polar a b) * X^(i*2+j) +
      C (3*polar b a) * X^(j*2+i) + C (form b) * X^(j*3) := by
  simp only [form,polar,map_add,map_mul,map_pow,map_ofNat,pow_add,pow_mul]
  ring

theorem asymmetric {i j : ℕ} {N : K} (ch : (3:K) ≠ 0) (hn : N ≠ 0)
    (pat : (i=1 ∧ j=4) ∨ (i=2 ∧ j=5))
    (e : form (fun k => C (u k) * X^i + C (v k) * X^j)= C N * X^9) :
    Separate u v := by
  rw [pair_form] at e
  intro eq
  rcases pat with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have r := congrArg (fun P : K[X] => P.coeff 6) e
    have t := congrArg (fun P : K[X] => P.coeff 9) e
    simp only [coeff_add,coeff_C_mul_X_pow] at r t
    norm_num at r t
    have h := eq.mp (r.resolve_left ch)
    exact hn (by rw [←t,h,mul_zero])
  · have r := congrArg (fun P : K[X] => P.coeff 12) e
    have t := congrArg (fun P : K[X] => P.coeff 9) e
    simp only [coeff_add,coeff_C_mul_X_pow] at r t
    norm_num at r t
    have h := eq.mpr (r.resolve_left ch)
    exact hn (by rw [←t,h,mul_zero])

def reflect (u : V K) : V K := ![u 1,u 0,u 2]

theorem mirror (u : V K) : ¬ Separate u (reflect u) := by
  have h : polar u (reflect u) = polar (reflect u) u := by
    simp [reflect,polar]
    ring
  intro p
  exact p (by rw [h])

#print axioms asymmetric
end ThreeCubesResearch.CubicReturn

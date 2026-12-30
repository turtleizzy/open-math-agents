import Dec30QCRayPolar
import Mathlib.Tactic.ComputeDegree
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Two sextics governing common factors of the secant denominator. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

open Polynomial
noncomputable section

section
variable {K L : Type*} [CommRing K] [CommRing L] (a b d : K)

def pe : K[X] := re (Polynomial.C a) (Polynomial.C b) (Polynomial.C d) X
def pg : K[X] := rg (Polynomial.C a) (Polynomial.C b) (Polynomial.C d) X

theorem pe_deg : (pe a b d).natDegree ≤ 6 := by unfold pe re;compute_degree!
theorem pg_deg : (pg a b d).natDegree ≤ 6 := by unfold pg rg rc;compute_degree!

theorem pe_degree (h : a+b ≠ 0) : (pe a b d).natDegree = 6 := by
  unfold pe re
  compute_degree!

theorem pe_map (f : K →+* L) : (pe a b d).map f = pe (f a) (f b) (f d) := by
  simp [pe,re]
theorem pg_map (f : K →+* L) : (pg a b d).map f = pg (f a) (f b) (f d) := by
  simp [pg,rg,rc]

theorem pe_eval (t : K) : (pe a b d).eval t = re a b d t := by
  simp [pe,re]
theorem pg_eval (t : K) : (pg a b d).eval t = rg a b d t := by
  simp [pg,rg,rc]

theorem res_eval (t : K) :
    ∃ x y, re a b d t*x + rg a b d t*y = resultant (pe a b d) (pg a b d) 6 6 := by
  obtain ⟨u,v,_,_,e⟩ := exists_mul_add_mul_eq_C_resultant _ _ (pe_deg a b d)
    (pg_deg a b d) (Or.inl (by decide))
  refine ⟨u.eval t,v.eval t,?_⟩
  simpa [pe_eval,pg_eval] using congrArg (eval t) e

end

section
variable {K : Type*} [Field K] {a b d : K}

theorem pg_ne (a b : K) (h3 : (3:K) ≠ 0) (hd : d ≠ 0) : pg a b d ≠ 0 := by
  have f : (1-X+X^2:K[X]) ≠ 0 := by
    intro e
    have t := congrArg (eval 0) e
    simp at t
  unfold pg rg
  apply mul_ne_zero (mul_ne_zero X_ne_zero f)
  intro e
  have h : (rc (Polynomial.C a) (Polynomial.C b) (Polynomial.C d) X).coeff 2 =
      -3*d^2 := by
    have z : rc (Polynomial.C a) (Polynomial.C b) (Polynomial.C d) X =
        Polynomial.C (a^2-b^2) + Polynomial.C (3*b^2+3*d^2)*X +
        Polynomial.C (-3*d^2)*X^2 + Polynomial.C (a^2-b^2)*X^3 := by
      have z3 : Polynomial.C (3:K)=(3:K[X]) := by
        rw [show (3:K)=1+1+1 by ring,map_add,map_add,map_one]
        ring
      simp [rc,z3]
      ring
    rw [z]
    simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
    norm_num
  rw [e,coeff_zero] at h
  exact mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero _ hd) h.symm

end
end

#print axioms pg_ne
#print axioms pe_degree
#print axioms res_eval

end Kit

end ThreeCubesResearch.QC

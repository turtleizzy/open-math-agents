import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-! An auxiliary prime gives a progression of coprime values via the Sylvester resultant. -/
namespace ThreeCubesResearch.CubicBalance

open Polynomial

variable {p s : ℕ} {h c : ℤ}

theorem resultant_factor (f : ℤ[X]) (ps : s≠0) (pp : p.Prime)
    (fm : f.map (Int.castRingHom (ZMod p))=C (c:ZMod p))
    (cn : (c:ZMod p)≠0) (hn : (h:ZMod p)≠0) :
    ∃ J : ℤ, J≠0 ∧ ∀ i : ℤ, J∣i → IsCoprime (1+h*i^s) (f.eval i) := by
  let : Fact p.Prime := ⟨pp⟩
  let g : ℤ[X] := 1+C h*X^s
  have hg : g.natDegree≤s := natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le ..).trans (by simp))
  let J := f.resultant g f.natDegree s
  have en : J ≠ 0 := by
    have eg : g.coeff s=h := by
      simp [g,coeff_add,coeff_one,ps]
    suffices Int.castRingHom (ZMod p) J≠0 from
      fun e => this (by rw [e,map_zero])
    unfold J
    rw [←resultant_map_map,fm,resultant_C_left,coeff_map,eg,Int.coe_castRingHom]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ hn)) (pow_ne_zero _ cn)
  obtain ⟨a,b,_,_,e⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl hg (Or.inr ps)
  refine ⟨J,en,?_⟩
  intro i hi
  obtain ⟨r,hr⟩ := dvd_mul_of_dvd_right (dvd_pow hi ps) h
  have eq : f.eval i*a.eval i+(1+h*i^s)*b.eval i=J := by
    simpa [g,J] using congrArg (eval i) e
  exact ⟨1-b.eval i*r,-a.eval i*r,by linear_combination hr-r*eq⟩

#print axioms resultant_factor

end ThreeCubesResearch.CubicBalance

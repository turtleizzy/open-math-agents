import Dec30LadderCurve
import Mathlib.Algebra.Polynomial.Roots

/-! An overlap of twice the interpolation degree plus one identifies the rational function. -/
namespace ThreeCubesResearch.Ladder

open Polynomial

abbrev Slots (t : ℕ) := Fin (2*t+1)

/-- Distinct projective directions at the same power of the prime. -/
structure Distinct {t : ℕ} (f : Slots t → Sample) : Prop where
  inj : Function.Injective (dir ∘ f)
  nx : ∀ i, (f i).x≠0
  gs : ∀ i, (f i).g≠0

variable {t : ℕ} {f : Slots t → Sample} {P Q U V : ℚ[X]} {d : Sample}

theorem many (h : Distinct f) (p : P.natDegree≤2*t) (q : ∀ i, P.eval (dir (f i))=0) :
    P=0 := by
  exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero P h.inj q
    (by rw [Fintype.card_fin];omega)

theorem ordinary (h : Distinct f) (R : Curve t) (s : ∀ i, Fits R.P R.Q (f i)) : R.Q≠0 := by
  intro bad
  apply R.nonzero.elim _ (fun k => k bad)
  intro n
  apply n
  apply many h (by have := R.left;omega)
  intro i
  have e := s i
  rw [Fits,bad,eval_zero,mul_zero,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero
    (by exact_mod_cast h.gs i) (by exact_mod_cast h.nx i))

theorem cross (h : Distinct f) (R S : Curve t) (r : ∀ i, Fits R.P R.Q (f i))
    (s : ∀ i, Fits S.P S.Q (f i)) : R.P*S.Q=S.P*R.Q := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ h.inj
  · intro i
    have e := r i
    have u := s i
    unfold Fits at e u
    rw [Function.comp_apply,eval_mul,eval_mul]
    apply mul_left_cancel₀ (mul_ne_zero
      (show ((f i).g:ℚ)≠0 by exact_mod_cast h.gs i)
      (show ((f i).x:ℚ)≠0 by exact_mod_cast h.nx i))
    linear_combination S.Q.eval (dir (f i))*e - R.Q.eval (dir (f i))*u
  · have l := R.left
    have k := R.right
    have x := S.left
    have y := S.right
    rw [Fintype.card_fin]
    exact max_lt (natDegree_mul_le.trans_lt (by omega)) (natDegree_mul_le.trans_lt (by omega))

theorem pass (a : P*V=U*Q) (n : V.eval (dir d)≠0) (h : Fits U V d) : Fits P Q d := by
  have e := congrArg (eval (dir d)) a
  rw [eval_mul,eval_mul] at e
  unfold Fits at *
  apply mul_left_cancel₀ n
  linear_combination Q.eval (dir d)*h + ((d.g:ℚ)*d.x)*e

#print axioms cross
#print axioms pass

end ThreeCubesResearch.Ladder

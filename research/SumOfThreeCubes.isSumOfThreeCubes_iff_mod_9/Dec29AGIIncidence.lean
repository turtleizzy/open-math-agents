import RichmondTwoChordAvoidance
import Mathlib.Tactic

/-! A homogeneous degree-eighteen equation for the denominator
of a single Richmond chord. -/
namespace ThreeCubesResearch.AGI.Incidence
open ThreeCubesResearch.CubicPath
open ThreeCubesResearch.RichmondTwoChordAvoidance
open Polynomial

set_option maxHeartbeats 1200000
variable {R : Type*} [CommRing R]

def compact (n u v : R) : Point R :=
  let a := n*v^3
  let b := 9*u^3
  ![3*a*b^2-b^3-a^3,3*a*b*(b-a),a^3+b^3,9*u^2*v*(a^2-a*b+b^2)]

theorem compact_eq (n u v : R) :
    projective n u v = scale u (compact n u v) := by
  funext i
  fin_cases i <;> simp [projective,compact,scale]
  ring

theorem compact_on (n u v : R) : On n (compact n u v) := by
  simp [On,compact]
  ring

theorem on_return {n : R} (A : Point R) (h : On n A) (u v : R) :
    On n (chord n A (compact n u v)) := chord_on h (compact_on n u v)

theorem flex (n u : R) (A : Point R) :
    chord n A (compact n u 0) =
      scale (3^12*u^18*(A 0+A 2)) ![A 2,A 1,A 0,A 3] := by
  funext i
  fin_cases i <;> simp [chord,mix,compact,scale] <;> ring

noncomputable def poly (n v x y z d : R) : R[X] :=
  C (531441*d*(x+z))*X^18 +
  C (531441*v*(x^2-z^2))*X^17 -
  C (354294*d*n*v^3*x)*X^15 -
  C (59049*n*v^4*(4*x^2+3*y^2-z^2))*X^14 +
  C (59049*d*n^2*v^6*(x+y))*X^12 +
  C (6561*n^2*v^7*(4*x^2+6*y^2-z^2))*X^11 +
  C (1458*d*n^3*v^9*(x-9*y+z))*X^9 -
  C (729*n^3*v^10*(2*x^2+6*y^2+z^2))*X^8 -
  C (243*d*n^4*v^12*(2*x-3*y))*X^6 -
  C (81*n^4*v^13*(x^2-3*y^2-z^2))*X^5 +
  C (9*n^5*v^16*(x^2-z^2))*X^2 +
  C (d*n^6*v^18*(x+z))

theorem value (n u v x y z d : R) :
    (poly n v x y z d).eval u =
      chord n ![x,y,z,d] (compact n u v) 3 := by
  simp [poly,chord,mix,compact]
  ring

theorem degree (n v x y z d : R) : (poly n v x y z d).natDegree ≤ 18 := by
  unfold poly
  compute_degree

private theorem vanish {n v x y z d : R} (h : poly n v x y z d = 0) :
    3^12*v*(x^2-z^2)=0 ∧
    - (3^10*n*v^4*(4*x^2+3*y^2-z^2))=0 ∧
    3^8*n^2*v^7*(4*x^2+6*y^2-z^2)=0 := by
  have h17 := congrArg (fun f : R[X] => f.coeff 17) h
  have h14 := congrArg (fun f : R[X] => f.coeff 14) h
  have h11 := congrArg (fun f : R[X] => f.coeff 11) h
  simp only [poly,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C,coeff_zero] at h17 h14 h11
  norm_num at h17 h14 h11 ⊢
  exact ⟨h17,h14,h11⟩

variable {K : Type*} [Field K]

theorem nonzero {n v x y z d : K}
    (h3 : (3:K)≠0) (hv : v≠0)
    (mark : x^2≠z^2 ∨ (n≠0 ∧ (x≠0 ∨ y≠0 ∨ z≠0))) :
    poly n v x y z d ≠ 0 := by
  intro h
  have ⟨h17,h14,h11⟩ := vanish h
  have eq : x^2-z^2=0 :=
    (mul_eq_zero.mp h17).resolve_left (mul_ne_zero (pow_ne_zero 12 h3) hv)
  rcases mark with hxz|⟨hn,hxyz⟩
  · exact hxz (sub_eq_zero.mp eq)
  have e1 : 4*x^2+3*y^2-z^2 = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp h14)).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 10 h3) hn) (pow_ne_zero 4 hv))
  have e2 : 4*x^2+6*y^2-z^2 = 0 :=
    (mul_eq_zero.mp h11).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 8 h3) (pow_ne_zero 2 hn)) (pow_ne_zero 7 hv))
  have x0 : 3*x^2=0 := by linear_combination 2*e1-e2-eq
  have y0 : 3*y^2=0 := by linear_combination e2-e1
  have z0 : 3*z^2=0 := by linear_combination x0-3*eq
  have kill (a : K) (ha : 3*a^2=0) : a=0 :=
    Classical.byContradiction fun h => (mul_ne_zero h3 (pow_ne_zero 2 h)) ha
  exact hxyz.elim (fun h => h (kill x x0))
    (Or.rec (fun h => h (kill y y0)) (fun h => h (kill z z0)))

theorem finite_field {p : ℕ} [Fact p.Prime] (hp : 19 ≤ p)
    {n v x y z d : ZMod p} (hv : v ≠ 0)
    (hm : x^2≠z^2 ∨ (n≠0 ∧ (x≠0 ∨ y≠0 ∨ z≠0))) :
    ∃ u : ZMod p, chord n ![x,y,z,d] (compact n u v) 3 ≠ 0 := by
  have h3 : (3:ZMod p)≠0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<p))
      ((CharP.cast_eq_zero_iff _ p 3).1 h)
  have hne : poly n v x y z d ≠ 0 := nonzero h3 hv hm
  have hdeg := degree n v x y z d
  obtain ⟨u,hu⟩ := (poly n v x y z d).exists_eval_ne_zero_of_natDegree_lt_card hne (by
    rw [Cardinal.mk_fintype,ZMod.card]
    exact_mod_cast (show (poly n v x y z d).natDegree < p by omega))
  exact ⟨u,by rw [← value]; exact hu⟩

def test (n t : R) := chord n (infinity (1:R)) (compact n t 1) 3

theorem flex_test (n v b t : R) :
    chord n (infinity b) (compact n (t*v) v) 3 = b^2*v^18*test n t := by
  simp [test,chord_infinity_left,swap,scale,compact]
  ring

private def finiteTest (p : ℕ) [NeZero p] : Prop :=
  ∀ n : ZMod p, test n 1 ≠ 0 ∨ test n (-1) ≠ 0

theorem small_cases : finiteTest 2 ∧ finiteTest 5 ∧ finiteTest 7 ∧
    finiteTest 11 ∧ finiteTest 13 ∧ finiteTest 17 ∧ finiteTest 71 := by
  unfold finiteTest
  decide +kernel

#print axioms on_return
#print axioms value
#print axioms flex_test
#print axioms small_cases
#print axioms nonzero
#print axioms finite_field
end ThreeCubesResearch.AGI.Incidence

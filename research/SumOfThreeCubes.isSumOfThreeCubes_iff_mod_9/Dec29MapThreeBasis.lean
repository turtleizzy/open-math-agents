import Dec29MapThreeNorm
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases

/-! Representative and coefficient comparison in a pure cubic algebra. -/
namespace ThreeCubesResearch.MapThree

open Polynomial

variable {K : Type*} [Field K]

abbrev RootRing (a : K) := AdjoinRoot (X^3-C a)

noncomputable def small (x y z : K) : K[X] := C x + C y*X+C z*X^2

theorem small_repr {a : K} (r : RootRing a) :
    ∃ x y z : K, AdjoinRoot.mk (X^3-C a) (small x y z)=r := by
  have hm := monic_X_pow_sub_C a (show (3:ℕ)≠0 by decide)
  let q := AdjoinRoot.modByMonicHom hm r
  have hq : q.natDegree < 3 := by
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective (g:=X^3-C a) r
    have hn : (X^3-C a) ≠ (1:K[X]) := by
      intro e
      have d := congrArg natDegree e
      rw [natDegree_X_pow_sub_C,natDegree_one] at d
      omega
    dsimp [q]
    simpa only [natDegree_X_pow_sub_C] using natDegree_modByMonic_lt p hm hn
  refine ⟨q.coeff 0,q.coeff 1,q.coeff 2,?_⟩
  have he : q=small (q.coeff 0) (q.coeff 1) (q.coeff 2) := by
    simpa [small,Finset.sum_range_succ] using as_sum_range_C_mul_X_pow' q hq
  rw [← he]
  exact AdjoinRoot.mk_leftInverse hm r

theorem small_zero {x y z a : K}
    (h : AdjoinRoot.mk (X^3-C a) (small x y z)=0) : x=0 ∧ y=0 ∧ z=0 := by
  have hz := AdjoinRoot.mk_eq_zero.mp h
  have hs : small x y z=0 := by
    apply eq_zero_of_dvd_of_natDegree_lt hz
    rw [natDegree_X_pow_sub_C]
    unfold small
    compute_degree!
  have hc (i : ℕ) := congrArg (fun f : K[X] => f.coeff i) hs
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  norm_num [small,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C] at h0 h1 h2
  exact ⟨h0,h1,h2⟩

theorem cubic_relation {x y z a b : K}
    (h : (AdjoinRoot.mk (X^3-C a) (small x y z))^3=AdjoinRoot.of _ b) :
    x^3+a*y^3+a^2*z^3+6*a*x*y*z-b=0 ∧
    3*(x^2*y+a*x*z^2+a*y^2*z)=0 ∧ 3*(x^2*z+x*y^2+a*y*z^2)=0 := by
  apply small_zero (a:=a)
  let f := AdjoinRoot.mk (X^3-C a)
  have eq : f X^3 = f (C a) := by
    rw [← map_pow]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact AdjoinRoot.mk_self)
  change (f (small x y z))^3=AdjoinRoot.of (X^3-C a) b at h
  rw [← AdjoinRoot.mk_C] at h
  change _ = f (C b) at h
  change f _=0
  simp only [small,map_add,map_mul,map_pow,map_sub,map_ofNat] at h ⊢
  rw [← eq]
  linear_combination h

#print axioms small_repr
#print axioms small_zero
#print axioms cubic_relation

end ThreeCubesResearch.MapThree

import Dec30VTCompressed
import Mathlib.FieldTheory.Finite.GaloisField

/-! A finite extension of size exceeding the old total degree supplies a new coprime polynomial. -/
namespace ThreeCubesResearch.VT.Log

open Polynomial Finset
open scoped Classical

set_option maxHeartbeats 2300000

noncomputable section

variable {d : ℕ} {S : Finset ℕ} {P : ℕ → Poly}

theorem fresh (z : d≠0) (R : Poly) (v : R≠0) (h : R.natDegree<3^d) :
    ∃ x : GaloisField 3 d, aeval x R≠0 := by
  let K := GaloisField 3 d
  let : Fintype K := Fintype.ofFinite _
  have e : Fintype.card K=3^d := by
    rw [←Nat.card_eq_fintype_card]; exact GaloisField.card 3 d z
  let U := R.map (algebraMap (ZMod 3) K)
  have u : U≠0 := Polynomial.map_ne_zero v
  have k : U.natDegree<3^d := natDegree_map_le.trans_lt h
  obtain ⟨x,y⟩ := exists_eval_ne_zero_of_natDegree_lt_card U u (by
    rw [Cardinal.mk_fintype,e];exact_mod_cast k)
  exact ⟨x,by rw [←eval_map_algebraMap];exact y⟩

theorem separable (z : d≠0) (x : GaloisField 3 d) :
    derivative (minpoly (ZMod 3) x)≠0 := by
  have e : x^(3^d)=x := by
    let : Fintype (GaloisField 3 d) := Fintype.ofFinite _
    rw [←GaloisField.card 3 d z,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have a : aeval x (X^(3^d)-X : Poly)=0 := by rw [map_sub,map_pow,aeval_X,e,sub_self]
  obtain ⟨q,b⟩ := (minpoly.isIntegrallyClosed_dvd_iff (IsIntegral.of_finite (ZMod 3) x) _).mp a
  intro u
  have v := congrArg (fun p : Poly => aeval x (derivative p)) b
  have w : ((3^d:ℕ):ZMod 3)=0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self _ z)
  simp only [map_sub,derivative_pow,derivative_X,w,map_zero,zero_mul,derivative_mul,u,
    zero_add,map_mul,minpoly.aeval] at v
  simp at v

theorem marker (z : d≠0) (v : Coding P S) (t : 1+cost P S<3^d) :
    ∃ Q : Poly, Q.coeff 0≠0 ∧ 0<Q.natDegree ∧ Q.natDegree≤d ∧ derivative Q≠0 ∧
      ∀ p∈S, IsCoprime Q (P p) := by
  have w := nonzero (base P S 0 v.zero).1
  have i : (X*den P S).natDegree<3^d := by rw [natDegree_mul X_ne_zero w,natDegree_X,deg_den P v];exact t
  obtain ⟨x,y⟩ := fresh z _ (mul_ne_zero X_ne_zero w) i
  rw [map_mul,aeval_X] at y
  have l := IsIntegral.of_finite (ZMod 3) x
  refine ⟨minpoly (ZMod 3) x,minpoly.coeff_zero_ne_zero l (left_ne_zero_of_mul y),
    minpoly.natDegree_pos l,(minpoly.natDegree_le (A:=ZMod 3) x).trans_eq (GaloisField.finrank 3 z),
    separable z x,?_⟩
  intro p k
  apply (minpoly.irreducible l).coprime_iff_not_dvd.mpr
  intro a
  apply right_ne_zero_of_mul y
  exact (minpoly.isIntegrallyClosed_dvd_iff l _).mpr (a.trans (dvd_prod_of_mem P k))

#print axioms marker

end

end ThreeCubesResearch.VT.Log

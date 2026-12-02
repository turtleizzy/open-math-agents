import FlexAvoidance
import SpliceSupport
import CubicGapReturn

/-! Simultaneous exact removal of both input denominators on a parameter
line. The characteristic-zero elimination input is coprimality over ℚ of
the two old polynomials and of their product with each new polynomial. -/
namespace ThreeCubesResearch.CubicGapChordSelection
open Polynomial Finset

theorem local_unit {D : ℤ[X]} (deg : D.natDegree≤6) (p : ℕ) (hp : p.Prime)
    (exception : (p:ℤ)∣D.eval 0 → 6<p ∧ D.map (Int.castRingHom (ZMod p))≠0) :
    ∃ t : ℤ, ¬(p:ℤ)∣D.eval t := by
  by_cases h : (p:ℤ)∣D.eval 0
  · let : Fact p.Prime := ⟨hp⟩
    obtain ⟨big,nz⟩ := exception h
    by_contra! all
    apply nz
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.injective_id (α:=ZMod p))
    · intro x
      have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (all (x.val:ℤ))
      have cast : (Int.castRingHom (ZMod p)) (D.eval (x.val:ℤ))=0 := e
      rw [←Polynomial.eval_map_apply] at cast
      simpa using cast
    · exact (natDegree_map_le.trans deg).trans_lt (by simpa using big)
  · exact ⟨0,h⟩

private theorem cop_of_bound {r x y : ℤ} (unit : IsCoprime r x)
    (bound : ∀ p : ℤ, p∣x → p∣y → p∣r) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def]
  apply Nat.coprime_of_dvd
  intro p hp px py
  have dx := Int.natCast_dvd.mpr px
  have dy := Int.natCast_dvd.mpr py
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (unit.isUnit_of_dvd' (bound _ dx dy) dx)

/-- A whole progression, so any finite further list of forbidden levels can
be excluded. The parameter line may carry any finite number of outputs. -/
theorem line_progression {ι : Type*} [Fintype ι] (P Q : ℤ[X]) (N : ι→ℤ[X])
    (M : ℤ) (hM : M≠0) (pn : P≠0) (qn : Q≠0) (deg : (P*Q).natDegree≤6)
    (localData : ∀ p : ℕ, p.Prime → (p:ℤ)∣(P*Q).eval 0 →
      6<p ∧ (P*Q).map (Int.castRingHom (ZMod p))≠0)
    (old : IsCoprime (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)))
    (new : ∀ i, IsCoprime ((P*Q).map (Int.castRingHom ℚ)) ((N i).map (Int.castRingHom ℚ))) :
    ∃ t L : ℤ, 0<L ∧ ∀ k : ℤ,
      let s := t+k*L
      IsCoprime M ((P*Q).eval s) ∧ IsCoprime (P.eval s) (Q.eval s) ∧
        ∀ i, IsCoprime ((P*Q).eval s) ((N i).eval s) := by
  classical
  obtain ⟨r,rn,rb⟩ := SpliceSupport.common_bound P Q pn old
  choose b bn bd using fun i => SpliceSupport.common_bound (P*Q) (N i) (mul_ne_zero pn qn) (new i)
  let J := M*r*∏ i, b i
  have jn : J≠0 := mul_ne_zero (mul_ne_zero hM rn) (Finset.prod_ne_zero_iff.mpr (by simpa using bn))
  obtain ⟨t,ut⟩ := FlexAvoidance.select (P*Q) J.natAbs (Int.natAbs_ne_zero.mpr jn)
    (fun p hp => local_unit deg p hp (localData p hp))
  refine ⟨t,|J|,abs_pos.mpr jn,fun k => ?_⟩
  let s := t+k*|J|
  have hmod : t≡s [ZMOD |J|] := Int.modEq_iff_dvd.mpr ⟨k,by dsimp [s]; ring⟩
  have hm : (P*Q).eval t≡(P*Q).eval s [ZMOD |J|] :=
    Int.modEq_of_dvd (hmod.dvd.trans (sub_dvd_eval_sub _ _ _))
  have unit : IsCoprime J ((P*Q).eval s) := by
    have oldunit : IsCoprime |J| ((P*Q).eval t) := by simpa only [Int.natCast_natAbs] using ut
    exact (IsCoprime.abs_left_iff ..).mp (CubicValueCRT.transfer_coprime oldunit hm.symm.dvd)
  have ur := unit.of_mul_left_left.of_mul_left_right
  have ub := unit.of_mul_left_right
  refine ⟨unit.of_mul_left_left.of_mul_left_left,?_,fun i => ?_⟩
  · apply cop_of_bound (r:=r) (ur.of_isCoprime_of_dvd_right ?_) (fun p => rb p s)
    rw [eval_mul]; exact dvd_mul_right _ _
  · exact cop_of_bound (ub.of_isCoprime_of_dvd_left (dvd_prod_of_mem _ (mem_univ i)))
      (fun p => bd i p s)

/-- If the old denominators are prime to a *raw* output denominator, the
same is true after any valid normalization. -/
theorem after_normalization {P Q D d : ℤ} (cop : IsCoprime (P*Q) D) (norm : d∣D) :
    IsCoprime P d ∧ IsCoprime Q d := by
  have h := cop.of_isCoprime_of_dvd_right norm
  exact ⟨h.of_mul_left_left,h.of_mul_left_right⟩

#print axioms line_progression
#print axioms after_normalization
end ThreeCubesResearch.CubicGapChordSelection

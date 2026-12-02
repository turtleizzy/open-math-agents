import SquarefreeCubicSector
import CubicCancellation

/-! Distinct irreducible denominator polynomials share only a fixed finite set
of primes at primitive inputs. Preserving the baseline modulo their resultants
therefore preserves pairwise coprimality of all reduced denominators. -/
namespace ThreeCubesResearch.SquarefreeCubicSeparation

open Finset CubicPath PrimeDenominatorForms SquarefreeCubicSector

noncomputable def rationalPolynomial (f : Cubic) := polynomial (f 0) (f 1) (f 2) (f 3)

private theorem two_bound (f g : Cubic) (lead : f 0 ≠ 0)
    (cop : IsCoprime (rationalPolynomial f) (rationalPolynomial g)) :
    ∃ R : ℕ, 0<R ∧ ∀ x y : ℤ, IsCoprime x y → ∀ p : ℕ,
      (p:ℤ) ∣ evaluate f x y → (p:ℤ) ∣ evaluate g x y → p ∣ R := by
  let V (i j : Fin 4) := if j=3 then f i else g i
  have cp (i : Fin 3) : IsCoprime (CubicCancellation.coordinates (V 0) (V 1) (V 2) (V 3) 3)
      (CubicCancellation.coordinates (V 0) (V 1) (V 2) (V 3) i.castSucc) := by
    fin_cases i <;> exact cop
  obtain ⟨R,nz,bound⟩ := CubicCancellation.bound_of_coordinates
    (V 0) (V 1) (V 2) (V 3) (by simpa [V] using lead) cp
  refine ⟨R.natAbs,Int.natAbs_pos.mpr nz,fun x y h p pf pg => Int.natCast_dvd.mp ?_⟩
  exact bound x y p h pf 0 pg

theorem common_bound {k : ℕ} (F : Fin k → Cubic) (lead : ∀ i, F i 0 ≠ 0)
    (cop : Pairwise fun i j => IsCoprime (rationalPolynomial (F i)) (rationalPolynomial (F j))) :
    ∃ R : ℕ, 0<R ∧ ∀ i j, i≠j → ∀ x y : ℤ, IsCoprime x y → ∀ p : ℕ,
      (p:ℤ) ∣ evaluate (F i) x y → (p:ℤ) ∣ evaluate (F j) x y → p ∣ R := by
  classical
  have two (i j : Fin k) : ∃ R : ℕ, 0<R ∧ (i≠j → ∀ x y : ℤ, IsCoprime x y →
      ∀ p : ℕ, (p:ℤ) ∣ evaluate (F i) x y → (p:ℤ) ∣ evaluate (F j) x y → p ∣ R) := by
    by_cases h : i=j
    · exact ⟨1,by decide,fun ne => (ne h).elim⟩
    · obtain ⟨R,pos,all⟩ := two_bound (F i) (F j) (lead i) (cop h)
      exact ⟨R,pos,fun _ => all⟩
  choose R pos bind using two
  refine ⟨∏ i, ∏ j, R i j,prod_pos (fun i _ => prod_pos (fun j _ => pos i j)),?_⟩
  intro i j ne x y prim p fi fj
  exact (bind i j ne x y prim p fi fj).trans
    ((dvd_prod_of_mem (R i) (mem_univ j)).trans (dvd_prod_of_mem (fun l => ∏ t, R l t) (mem_univ i)))

theorem deform {k e : ℕ} (hk : 0<k) (F : Fin k → Cubic) (H : Fin e → Cubic)
    (lead : ∀ i, F i 0 ≠ 0) (irr : ∀ i, Irreducible (rationalPolynomial (F i)))
    (cop : Pairwise fun i j => IsCoprime (rationalPolynomial (F i)) (rationalPolynomial (F j)))
    (r s : ℤ) (prim : IsCoprime r s) (C : Fin k → ℕ) (D : Fin k → ℤ)
    (positive : ∀ i, 0<C i) (base : ∀ i, evaluate (F i) r s = (C i:ℤ)*D i)
    (sq : ∀ i, Squarefree (D i).natAbs) (dis : Pairwise fun i j => (D i).natAbs.Coprime (D j).natAbs)
    (sector : ∀ j, 0<evaluate (H j) r s) {M : ℕ} (hM : 0<M) (L : ℕ) :
    ∃ (x y : ℤ) (W : Fin k → ℤ), IsCoprime x y ∧
      x ≡ r [ZMOD (M:ℤ)] ∧ y ≡ s [ZMOD (M:ℤ)] ∧
      (∀ j, (L:ℤ)<evaluate (H j) x y) ∧ (Pairwise fun i j => (W i).natAbs.Coprime (W j).natAbs) ∧
      ∀ i, evaluate (F i) x y = (C i:ℤ)*W i ∧ Squarefree (W i).natAbs ∧
        W i ≡ D i [ZMOD (M:ℤ)] ∧
        ∀ p : ℕ, p.Prime → p≤L → (p:ℤ) ∣ W i → (p:ℤ) ∣ D i := by
  obtain ⟨R,pos,bound⟩ := common_bound F lead cop
  obtain ⟨x,y,W,xy,xm,ym,ineq,all⟩ := SquarefreeCubicSector.deform hk F H lead irr r s prim C D
    positive base sq sector (Nat.mul_pos hM pos) L
  have md : (M:ℤ) ∣ ((M*R:ℕ):ℤ) := by exact_mod_cast dvd_mul_right M R
  refine ⟨x,y,W,xy,xm.of_dvd md,ym.of_dvd md,ineq,?_,fun i => ⟨(all i).1,
    (all i).2.1,(all i).2.2.1.of_dvd md,(all i).2.2.2⟩⟩
  intro i j ne
  apply Nat.coprime_of_dvd
  intro p hp pi pj
  have lift (t : Fin k) (pw : p ∣ (W t).natAbs) : (p:ℤ) ∣ evaluate (F t) x y :=
    (all t).1.symm ▸ dvd_mul_of_dvd_right (Int.natCast_dvd.mpr pw) _
  have pr := bound i j ne x y xy p (lift i pi) (lift j pj)
  have pm : (p:ℤ) ∣ ((M*R:ℕ):ℤ) := by exact_mod_cast pr.trans (dvd_mul_left R M)
  have old (t : Fin k) (pw : p ∣ (W t).natAbs) : p ∣ (D t).natAbs := by
    apply Int.natCast_dvd.mp
    exact Int.modEq_zero_iff_dvd.mp (((all t).2.2.1.of_dvd pm).symm.trans
      (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd.mpr pw)))
  exact hp.not_dvd_one ((dis ne) ▸ Nat.dvd_gcd (old i pi) (old j pj))

#print axioms common_bound
#print axioms deform
end ThreeCubesResearch.SquarefreeCubicSeparation

import SquarefreeCubicParameters
import Mathlib.Data.Nat.GCD.BigOperators

/-! A common grid for finitely many binary cubics, retaining a prescribed
parameter residue and avoiding any given finite set of small primes. -/
namespace ThreeCubesResearch.SquarefreeCubicCongruences

open SquarefreeCubicGrid PrimeDenominatorForms

theorem coord_class (M A Y i : ℕ) : coord M A Y i ≡ A [MOD M] := by
  simp [coord, Nat.ModEq]

theorem form_congr {a b c d : ℤ} {N u v U V : ℕ} (hu : u ≡ U [MOD N]) (hv : v ≡ V [MOD N]) :
    (form a b c d u v : ZMod N) = (form a b c d U V : ZMod N) := by
  simp only [form, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    (ZMod.natCast_eq_natCast_iff ..).mpr hu, (ZMod.natCast_eq_natCast_iff ..).mpr hv]

end ThreeCubesResearch.SquarefreeCubicCongruences

namespace ThreeCubesResearch.SquarefreeCubicJointGrid

open Finset PrimeDenominatorForms SquarefreeCubicGrid SquarefreeCubicCongruences

theorem grid_classes {N : ℕ} (hN : 0 < N) (U V K : ℕ) (hK : N ≤ K) (f g : ℕ → ℕ) :
    ∃ M A B : ℕ, 0 < M ∧ K ≤ M ∧ A < M ∧ B < M ∧ N ∣ M ∧
      A ≡ U [MOD N] ∧ B ≡ V [MOD N] ∧ (∀ p : ℕ, p.Prime → K < p → ¬p ∣ M) ∧
      ∀ p : ℕ, p.Prime → p ≤ K → ∀ Y i j : ℕ,
        (p ∣ N → coord M A Y i ≡ U [MOD p] ∧ coord M B Y j ≡ V [MOD p]) ∧
        (¬p ∣ N → coord M A Y i ≡ f p [MOD p] ∧ coord M B Y j ≡ g p [MOD p]) := by
  classical
  let S := (range (K+1)).filter fun p => p.Prime ∧ ¬p ∣ N
  let q := ∏ p ∈ S, p
  have prim {p : ℕ} (hp : p ∈ S) : p.Prime := (mem_filter.mp hp).2.1
  have nz : ∀ p ∈ S, id p ≠ 0 := fun p hp => (prim hp).ne_zero
  have pp : Set.Pairwise (↑S : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp l hl ne; exact (Nat.coprime_primes (prim hp) (prim hl)).mpr ne
  let residue (w : ℕ → ℕ) := (Nat.chineseRemainderOfFinset w id S nz pp).val
  have qp : 0 < q := Finset.prod_pos fun _ hp => (prim hp).pos
  have cop : N.Coprime q := Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((prim hp).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2).symm
  let M := N*q*K.factorial
  let ab (u : ℕ) (w : ℕ → ℕ) := (Nat.chineseRemainder cop u (residue w)).val
  have mp := Nat.mul_pos (Nat.mul_pos hN qp) (Nat.factorial_pos K)
  have nm : N ∣ M := ⟨q*K.factorial,by dsimp [M]; ring⟩
  have qm : q ∣ M := ⟨N*K.factorial,by dsimp [M]; ring⟩
  have km : K ≤ M := K.self_le_factorial.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hN qp))
  have ab_lt (u : ℕ) (w : ℕ → ℕ) : ab u w < M :=
    (Nat.chineseRemainder_lt_mul cop u (residue w) hN.ne' qp.ne').trans_le
      (Nat.le_mul_of_pos_right _ (Nat.factorial_pos K))
  have ab_N (u : ℕ) (w : ℕ → ℕ) : ab u w ≡ u [MOD N] := (Nat.chineseRemainder cop u _).property.1
  refine ⟨M,ab U f,ab V g,mp,km,ab_lt ..,ab_lt ..,nm,ab_N ..,ab_N ..,?_,?_⟩
  · intro p hp pk
    have hn : ¬p ∣ N := fun e => (not_le_of_gt pk) ((Nat.le_of_dvd hN e).trans hK)
    have hq : p.Coprime q := Nat.coprime_prod_right_iff.mpr fun l hl =>
      (Nat.coprime_primes hp (prim hl)).mpr (by
        have := mem_range.mp (mem_filter.mp hl).1; omega)
    have hf : ¬p ∣ K.factorial := fun e => (not_le_of_gt pk) (hp.dvd_factorial.mp e)
    exact hp.coprime_iff_not_dvd.mp (((hp.coprime_iff_not_dvd.mpr hn).mul_right hq).mul_right
      (hp.coprime_iff_not_dvd.mpr hf))
  · intro p hp pk Y i j
    constructor
    · intro pn
      have one (u : ℕ) (w : ℕ → ℕ) (i : ℕ) : coord M (ab u w) Y i ≡ u [MOD p] :=
        ((coord_class ..).of_dvd (pn.trans nm)).trans ((ab_N u w).of_dvd pn)
      exact ⟨one ..,one ..⟩
    · intro pn
      have ps : p ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),hp,pn⟩
      have pq : p ∣ q := Finset.dvd_prod_of_mem (fun p : ℕ => p) ps
      have one (u : ℕ) (w : ℕ → ℕ) (i : ℕ) : coord M (ab u w) Y i ≡ w p [MOD p] :=
        ((coord_class ..).of_dvd (pq.trans qm)).trans
          (((Nat.chineseRemainder cop u (residue w)).property.2.of_dvd pq).trans
            ((Nat.chineseRemainderOfFinset w id S nz pp).property p ps))
      exact ⟨one ..,one ..⟩

end ThreeCubesResearch.SquarefreeCubicJointGrid

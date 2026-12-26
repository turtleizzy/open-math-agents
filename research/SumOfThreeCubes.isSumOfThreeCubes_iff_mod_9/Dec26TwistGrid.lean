import FiniteDenominators
import IntegerFiberGrid
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import SpliceSupport

/-! The first numerator and denominator in each of the five seed
families have no common root. A small integer grid verifies all five. -/
namespace ThreeCubesResearch.TwistSeed
open Polynomial FiniteDenominators SeedCoefficients IntegerFiberGrid

private def node (j : Fin 5) (i : Fin 18) : ℤ :=
  ![3,4,23,8,41] j + 746914928760*(i.val:ℤ)

private def value (s : ℤ) (l : List ℤ) : ℤ :=
  l.foldl (fun v a => s*v+a) 0

private theorem eval_poly (s : ℤ) (l : List ℤ) : (poly l).eval s = value s l := by
  suffices ∀ (cs : List ℤ) (P : ℤ[X]), (cs.foldl (fun f c => X*f+C c) P).eval s =
      cs.foldl (fun v a => s*v+a) (P.eval s) by
    simpa [poly,value] using this l 0
  intro cs
  induction cs with
  | nil => intro P; rfl
  | cons a cs ih => intro P; simp only [List.foldl_cons,ih,eval_add,eval_mul,eval_X,eval_C]

private theorem deg (j : Fin 5) (i : Fin 4) : (poly (rows j i)).natDegree ≤ 17 := by
  have bound : ∀ a b, (rows a b).length ≤ 17 := by decide
  have aux (l : List ℤ) (P : ℤ[X]) :
      (l.foldl (fun f c => X*f+C c) P).natDegree ≤ P.natDegree+l.length := by
    induction l generalizing P with
    | nil => simp
    | cons a l ih =>
      have e : (X*P+C a).natDegree ≤ P.natDegree+1 := by
        apply (natDegree_add_le _ _).trans
        rw [natDegree_C]
        apply max_le _ (Nat.zero_le _)
        exact natDegree_mul_le.trans (by rw [natDegree_X,add_comm])
      exact (ih _).trans (by simp only [List.length_cons]; omega)
  simpa [poly] using (aux (rows j i) 0).trans (by simpa using bound j i :
    (0:ℤ[X]).natDegree+(rows j i).length ≤ 17)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private theorem grid : ∀ (j : Fin 5) (i : Fin 18),
    let g := Int.gcd (value (node j i) (rows j 0)) (value (node j i) (rows j 3))
    0 < g ∧ g ≤ 64 := by decide +kernel

noncomputable def seed (j : Fin 5) (i : Fin 4) : ℤ[X] := poly (rows j i)

theorem separated (j : Fin 5) :
    IsCoprime ((seed j 0).map (Int.castRingHom ℚ)) ((seed j 3).map (Int.castRingHom ℚ)) := by
  classical
  let F : Bool → ℤ[X] := fun i => if i then seed j 3 else seed j 0
  have hn : F false ≠ 0 := by
    have h : ∀ a : Fin 5, value 0 (rows a 0) ≠ 0 := by decide +kernel
    have hh := h j
    rw [←eval_poly] at hh
    intro hz
    change poly (rows j 0) = 0 at hz
    exact hh (by rw [hz,eval_zero])
  have he (G : ℤ[X]) (hG : ∀ i, G ∣ F i) : G.natDegree=0 := by
    have hi : Function.Injective (node j) := by
      intro x y e
      apply Fin.ext
      unfold node at e
      omega
    apply degree_zero_of_grid F G hG _ hi (B:=64) (L:=746914928760) (by decide)
    · intro x y
      exact Int.modEq_iff_dvd.mpr ⟨(y.val:ℤ)-x.val, by unfold node; ring⟩
    · intro x d hd
      have h0 : d ∣ (poly (rows j 0)).eval (node j x) := hd false
      have h3 : d ∣ (poly (rows j 3)).eval (node j x) := hd true
      rw [eval_poly] at h0 h3
      obtain ⟨hpos,hle⟩ := grid j x
      have le := (Nat.le_of_dvd hpos (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr h0)
        (Int.natAbs_dvd_natAbs.mpr h3))).trans hle
      have hcast := Int.natCast_natAbs d
      omega
    · have hdeg := (natDegree_le_of_dvd (hG false) hn).trans (deg j 0)
      simpa using Nat.lt_succ_of_le hdeg
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).2
  intro z
  rw [show Int.castRingHom ℚ=algebraMap ℤ ℚ by exact RingHom.ext_int _ _,
    aeval_map_algebraMap,aeval_map_algebraMap]
  obtain ⟨i,hi⟩ := no_common_root F ⟨false,hn⟩ he z
  cases i
  · exact Or.inl hi
  · exact Or.inr hi

#print axioms separated
end ThreeCubesResearch.TwistSeed

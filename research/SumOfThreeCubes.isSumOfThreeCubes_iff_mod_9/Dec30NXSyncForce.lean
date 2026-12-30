import Dec30NXSyncMerge

/-! An auxiliary congruence makes the prescribed norm larger than a chosen bound. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {m n B H : ℤ} {U : Eis}

theorem transfer (h : IsCoprime U.norm m) {V : Eis} (d : EqE m U V) : IsCoprime V.norm m :=
  cop_transfer d.norm h

theorem force (hb : B≠0) (hm : m≠0) (c : IsCoprime B m)
    (u : IsCoprime U.norm m) (H : ℤ) :
    ∃ l : ℤ, ∃ V : Eis, m∣l ∧ l≠0 ∧ IsCoprime B l ∧ IsCoprime V.norm l ∧ EqE m U V ∧
      ∀ R : Eis, EqE l V R → |H|<R.norm := by
  let a := |H|+1
  have t : 0<a := by dsimp [a];positivity
  have j : |H|<a^2 := by dsimp [a]; nlinarith [abs_nonneg H]
  obtain ⟨q,e,_,g⟩ := arbitrarily isCoprime_one_right (mul_ne_zero (mul_ne_zero hb hm) t.ne')
    one_ne_zero 1 0 (a^2)
  have w := (cop_transfer e isCoprime_one_left).symm
  have C := w.of_mul_left_left.of_mul_left_right
  let A : Eis := ⟨a,0⟩
  have f : A.norm=a^2 := by simp [A,norm_formula]
  obtain ⟨V,r,s⟩ := EqE.crt' C U A
  have d : IsCoprime A.norm q := by rw [f]; exact w.of_mul_left_right.pow_left
  refine ⟨m*q,V,dvd_mul_right _ _,mul_ne_zero hm (by omega),c.mul_right
    w.of_mul_left_left.of_mul_left_left,(transfer u r).mul_right (transfer d s),r,?_⟩
  intro R i
  have z := (s.trans (i.of_dvd (dvd_mul_left _ _))).norm
  rw [f] at z
  by_contra! h
  unfold Int.ModEq at z
  rw [Int.emod_eq_of_lt (sq_nonneg a) g,Int.emod_eq_of_lt (norm_nonneg R) (by omega)] at z
  omega

#print axioms force

end Sync

end ThreeCubesResearch.NX

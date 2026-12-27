import Dec27CySelect

/-! Real approximation and the separate simultaneous denominator cancellations use the same first two factors. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

open Unscaled

variable {n m S : ℤ} {A B C : Vec ℤ}

structure Adjustable (n m S : ℤ) (A B C : Vec ℤ) : Prop where
  initial : Result n (3*(m*n)) S A B C
  nonzero : N n A*N n B≠0
  classes : Tune n S m A B C

theorem make (h : Result n (3*(m*n)) S A B C) : Adjustable n m S A B C := by
  have cp := h.unitA.mul_right h.unitB
  have nz := force_ne (dvd_mul_right _ _) cp
  exact ⟨h,nz,tune h.product nz (by rwa [mul_assoc])⟩

theorem Adjustable.cancel (h : Adjustable n m S A B C) (k : ℕ) :
    ∃ r : ℤ, ∀ j : ℤ, let q := N n A*N n B
                     let t := r+q^k*j
                     m*q^k ∣ current n S m A B C t := by
  have i := h.initial
  have hd : m ∣ 3*(m*n) := dvd_mul_of_dvd_right (dvd_mul_right ..) _
  have l : Result n m S A B C := ⟨i.product,i.unitA.of_isCoprime_of_dvd_left hd,
    i.unitB.of_isCoprime_of_dvd_left hd,dvd_trans hd i.mod⟩
  exact cancel_both l h.classes (l.unitA.mul_right l.unitB) h.nonzero k

theorem adjustable (hn : n≠0) (h4 : n%9≠4) (h5 : n%9≠5) (hm : m≠0)
    (K : ℤ) {u v : ℝ} (hu : u<v) :
    ∃ S A B C, K < |S| ∧ Adjustable n m S A B C ∧
      (↑(ratio n S A B C):ℝ) ∈ Set.Ioo u v := by
  obtain ⟨s,X,Y,Z,k,i,a⟩ := dense hn h4 h5 (mul_ne_zero hm hn) K hu
  exact ⟨s,X,Y,Z,k,make i,a⟩

theorem adjustable_all (hn : n≠0) (h4 : n%9≠4) (h5 : n%9≠5) (hm : m≠0)
    {X Y Z : ℝ} (h : X*Y*Z=1)
    {U : Set (ℝ × ℝ × ℝ)} (hu : IsOpen U) (hz : (X,Y,Z) ∈ U) (K : ℤ) :
    ∃ S A B C, K < |S| ∧ Adjustable n m S A B C ∧
      ((↑(N n A):ℝ)/S,(↑(N n B):ℝ)/S,(↑(N n C):ℝ)/S) ∈ U := by
  obtain ⟨s,T,D,F,k,i,a⟩ := approximate hn h4 h5 (mul_ne_zero hm hn) h hu hz K
  exact ⟨s,T,D,F,k,make i,a⟩

#print axioms adjustable
#print axioms adjustable_all
#print axioms Adjustable.cancel

end
end ThreeCubesResearch.CycleMatrix

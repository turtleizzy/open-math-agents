import Dec30LBSecond
import Dec29RootBarrierCommon
import Dec29DyadicCountRow
import Dec29StrideLinear

/-! The gradient of a compatible row satisfies all profile conditions outside 3n. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

variable {n : ℤ} {T : ℕ → Vec}
open DyadicCount RootBarrier

def gradients (T : ℕ → Vec) (q : ℕ) : Vec := Grad (T q)

theorem good_three (h : q.Coprime (3*n.natAbs)) : IsCoprime (q:ℤ) 3 := by
  simpa [Int.isCoprime_iff_nat_coprime] using (Nat.coprime_mul_iff_right.mp h).1

theorem gradient_unit (v : (q:ℤ)^2 ∣ cube X-n) (g : q.Coprime n.natAbs) :
    ∃ T, dot T (Grad X) ≡ 1 [ZMOD (q:ℤ)] := by
  obtain ⟨a,b,e⟩ : IsCoprime n (q:ℤ) := by simpa [Int.isCoprime_iff_nat_coprime] using g.symm
  refine ⟨a • X,?_⟩
  apply Int.modEq_iff_dvd.mpr
  have u : (q:ℤ) ∣ cube X-n :=
    dvd_trans (dvd_pow_self _ (show (2:ℕ) ≠ 0 by decide)) v
  rw [show 1-dot (a • X) (Grad X) = b*q-a*(cube X-n) by
    rw [←e];simp [dot,cube,Grad];ring]
  exact dvd_sub (dvd_mul_left ..) (dvd_mul_of_dvd_right u _)

theorem profile (row : Row n T) (hn : n ≠ 0) :
    Profile (3*n.natAbs) (gradients T) := by
  refine ⟨Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hn),?_,?_⟩
  · intro q r d p i
    have x : FX.Mesh.congr q (T r) (T q) :=
      row.compatible q r (Nat.pos_of_dvd_of_pos d p) p d
    exact (Int.modEq_iff_dvd.mpr (x.grad i)).symm
  intro q p h
  exact gradient_unit (row.precise q p) (Nat.coprime_mul_iff_right.mp h).2

#print axioms profile

end
end ThreeCubesResearch.LB

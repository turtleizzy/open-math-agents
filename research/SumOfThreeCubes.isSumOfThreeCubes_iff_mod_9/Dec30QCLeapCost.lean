import Dec30QCLeapTangent

/-! A tangency on the affine line turns the cubic upper bound on the second charge into a linear bound at fixed first height. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem full (e : Rim.Center n t r h W X A D) (nn : n ≠ 0) (s : Simple W) :
    ∀ i, A i ≠ 0 := by
  intro i z
  have u : n*D^2*W i=t*A i^2 := congrFun e.grad i
  exact mul_ne_zero (mul_ne_zero nn (pow_ne_zero 2 e.lift.nz)) (s.nz i) (by simpa [z] using u)

theorem affine (e : Rim.Center n t r (240*h) W X A D) (nc : ∀ z : ℤ, z^3 ≠ n)
    (ph : 0 < h) (s : Simple W) (b : Box 2 h W) (c : Box 2 i V)
    (d : cross W V ≠ 0) (y : Tangency n t w W V) :
    Fit 2 (120000*h+i) (D*w-dot V A) := by
  have nn : n ≠ 0 := fun e => nc 0 (by simp [e])
  have k : 1000 ≤ (2:ℤ)^(240*h) :=
    (show 1000 ≤ (2:ℤ)^10 by decide).trans (pow_le_pow_right₀ (by decide) (by omega))
  have m := e.lift.fa
  have v := reverse_bound e nc (full e nn s) d y k m.size
  have step : |cube A| * sz (cross (cross W V) A) ≤
      (2:ℤ)^(3*(240*h)+2)*2^((h+i+1)+240*h+1) :=
    mul_le_mul m.cube.le ((b.cross c).cross m).size (sz_nonneg _) (by positivity)
  refine ⟨Nat.prime_two,v.trans ((mul_le_mul_of_nonneg_right step
    (by positivity : 0 ≤ ((2:ℤ)^(240*h))^476)).trans ?_)⟩
  change _ ≤ (2:ℤ)^(120000*h+i)
  rw [← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem exact_plane (e : Rim.Center n t r (240*h) W X A D) (nc : ∀ z : ℤ, z^3 ≠ n)
    (ph : 0 < h) (s : Simple W) (b : Box 2 h W) (c : Box 2 i V)
    (d : cross W V ≠ 0) (y : Tangency n t w W V)
    (u : (r:ℤ) ∣ dot V X-w) (hr : 2^g ≤ r) (p : 120000*h+i < g) : dot V A=D*w := by
  have f := (e.lift.near.dot V).symm.dvd
  rw [pow_one,MeshContact.dot_scale] at f
  have k : (r:ℤ) ∣ dot V A-D*w := by
    simpa only [mul_sub,sub_add_sub_cancel] using dvd_add f (dvd_mul_of_dvd_right u D)
  exact (sub_eq_zero.mp (Rim.zero (affine e nc ph s b c d y) p hr
    (by rw [← neg_sub,dvd_neg];exact k))).symm

#print axioms affine
#print axioms exact_plane
end
end Leap

end ThreeCubesResearch.QC

import Dec30QCSwellFill

/-! A single rational direction approximating the row on enough supported prime powers would force representation. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem track_approx (z : ∀ i, (d:ℤ) ∣ A i-D*U i) : Track d 1 (Grad A) U := by
  have c : Near d 1 A (D • U) := Near.of_dvd (fun i => by rw [pow_one]; exact z i)
  have w := c.grad.crossL (Grad U)
  rw [show Grad (D • U)=D^2 • Grad U by ext i;simp [Grad,mul_pow],
    cross_smul,diag,smul_zero] at w
  exact w

theorem Bounds.approx (e : Bounds S b d U) (a : A ≠ 0) (z : ∀ i, (d:ℤ) ∣ A i-D*U i) :
    (d:ℤ)*2^(root S b) < 2^(3*b^2+b)*sz A^2 := by
  have nz : Grad A ≠ 0 := by
    obtain ⟨i,h⟩ := exists_coord a
    exact fun v => pow_ne_zero 2 h (congrFun v i)
  have small : sz (Grad A) ≤ sz A^2 := by
    apply FX.Mesh.bound
    intro i
    rw [Grad,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (coord _ _) _
  exact (e.normal _ nz (track_approx z)).trans_le (mul_le_mul_of_nonneg_left small (by positivity))

theorem approx_criterion (row : Row n T) (s : Slow 1 3 T) (f : Active T S)
    (a : S.Nonempty) (x : ∀ᶠ b in atTop, ∃ d, Supported S d ∧ d ≤ 2^(3*b^2+b) ∧
      ∃ (A : Vec) (D : ℤ), A ≠ 0 ∧ (∀ i, (d:ℤ) ∣ A i-D*T d i) ∧
        2^(3*b^2+b)*sz A^2 ≤ (d:ℤ)*2^(root S b)) : IsSumOfThreeCubes n := by
  by_contra no
  obtain ⟨j,h⟩ := eventually_atTop.1 x
  obtain ⟨b,u,_,k⟩ := all_bounds row s no f a j
  obtain ⟨d,t,y,A,D,z,w,v⟩ := h b u
  exact ((k _ t y).approx z w).not_ge v

#print axioms track_approx
#print axioms Bounds.approx
#print axioms approx_criterion
end
end Swell

end ThreeCubesResearch.QC

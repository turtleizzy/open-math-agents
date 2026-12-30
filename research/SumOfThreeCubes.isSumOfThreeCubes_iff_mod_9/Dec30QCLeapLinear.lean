import Dec30QCLeapContract

/-! The reverse tangent defect is at most linear in the second observation height. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem defect_bound (s : 1000 ≤ L) (c : sz A ≤ L) (m0 : m ≠ 0) (x0 : x ≠ 0)
    (y : m*x*δ=3*l*cube A*polar A v^2)
    (b : |l| * sz v^4 ≤ |m| * sz P*L^472) :
    |δ| ≤ |cube A| * sz P*L^476 := by
  have lp : 0 < L := by omega
  have hp : 1 ≤ |x| := abs_pos.mpr x0
  have cp : |3*polar A v^2| ≤ L^4*sz v^4 := by
    have k := pow_le_pow_left₀ (abs_nonneg _) (polar_size s c v) 2
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 3)] at k
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 3),abs_pow]
    nlinarith [sq_nonneg |polar A v|]
  apply le_of_mul_le_mul_left _ (abs_pos.mpr m0)
  calc
    _ ≤ |m| * |x| * |δ| := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (abs_nonneg _) hp) (abs_nonneg _)
    _ = |m*x*δ| := by rw [abs_mul,abs_mul]
    _ = |l| * |cube A| * |3*polar A v^2| := by
      rw [y,show 3*l*cube A*polar A v^2=l*cube A*(3*polar A v^2) by ring,abs_mul,abs_mul]
    _ ≤ |l| * |cube A| * (L^4*sz v^4) := mul_le_mul_of_nonneg_left cp (by positivity)
    _ = |l| * sz v^4*(|cube A| * L^4) := by ring
    _ ≤ |m| * sz P*L^472*(|cube A| * L^4) := mul_le_mul_of_nonneg_right b (by positivity)
    _ = _ := by ring

theorem defect (ch : Chord n D E z A P v) (nc : ∀ z : ℤ, z^3 ≠ n)
    (v0 : v ≠ 0) (s : 1000 ≤ L) (c : sz A ≤ L) (a : ∀ i, A i ≠ 0)
    (p : dot V P=E*w) (h : dot W v=0) (g : cross W V ≠ 0)
    (u : polar (cross W V) A=0) (t : polar (cross W V) P=0) :
    D*w-dot V A ≠ 0 ∧ |D*w-dot V A| ≤ |cube A| * sz (cross (cross W V) A)*L^476 := by
  have b := transverse_ne g u (nonzero_cubes (a 0) (a 1) (a 2))
  obtain ⟨l,m,l0,f,y⟩ := weighted s c a (ch.good nc) v0 ch.tangent b
    (perpendicular ch.tangent u (ch.perp u t))
  have k := contraction ch p h f
  obtain ⟨m0,x0,d⟩ := nonzero_product ch nc v0 l0 k
  exact ⟨d,defect_bound s c m0 x0 k y⟩

#print axioms defect_bound
#print axioms defect
end
end Leap

end ThreeCubesResearch.QC

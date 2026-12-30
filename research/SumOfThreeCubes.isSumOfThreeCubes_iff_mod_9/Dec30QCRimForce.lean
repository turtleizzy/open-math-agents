import Dec30QCRimMinors

/-! The cubic minor bound forces parallelism when the modulus beats the cube of the test height. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem zero (h : Fit 2 i x) (y : i < j) (e : 2^j ≤ q) (d : (q:ℤ) ∣ x) : x=0 := by
  apply MeshSharp.zero_of_small_dvd d
  have z : (2:ℤ)^j ≤ q := by exact_mod_cast e
  exact h.le.trans_lt ((pow_lt_pow_right₀ h.pp y).trans_le z)

theorem force (a : cube A=n*D^3) (b : polar (A-D • X) A=0)
    (c : (q:ℤ) ∣ cube X-n) (g : dot (A-D • X) v=0) (l : Seven.parallel q v X)
    (nc : ∀ z : ℤ, z^3 ≠ n) (dn : D ≠ 0) (ma : Box 2 h A) (md : Fit 2 h D)
    (mv : Box 2 i v) (lo : 2^j ≤ q) (big : 39*h+27+3*i < j) : cross (Grad A) v=0 := by
  ext r
  have u := zero ((coefficients ma).mul
    (((md.pow 2).mul ((ma.grad.cross mv) r)).pow 3)) (by omega) lo (minors a b c g l r)
  have t := (mul_eq_zero.mp u).resolve_left (coeffs_ne nc dn a)
  have y := eq_zero_of_pow_eq_zero t
  exact (mul_eq_zero.mp y).resolve_left (pow_ne_zero _ dn)

theorem as_charge (row : Row n T) (s : Slow 1 3 T) (S : Finset ℕ) :
    ∃ K : ℤ, 0 < K ∧ ∀ q v, Supported S q → v ≠ 0 → Seven.parallel q v (T q) →
      |dot v (T q)| ≤ K*sz v^3 := by
  obtain ⟨K,k,h⟩ := charge_upper row s S 1 0
  exact ⟨K,k,fun q v f z l => by simpa only [charge,show dot v 0=0 by simp [dot],one_mul,zero_sub,abs_neg] using h q v f z l⟩

#print axioms force
#print axioms as_charge
end
end Rim

end ThreeCubesResearch.QC

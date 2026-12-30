import Dec30QCSwellNormal

/-! Transference to a lower tangent bound and a short tangent frame on the very same interval. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem low (l : 2^(3*b^2) ≤ q) : ((2:ℤ)^(root S b))^3 ≤ (q:ℤ)^2 := by
  have z : (2:ℤ)^(3*b^2) ≤ q := by exact_mod_cast l
  apply le_trans _ (pow_le_pow_left₀ (by positivity) z 2)
  rw [← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (by decide) (by unfold root;omega)

theorem high (u : q ≤ 2^(3*b^2+b)) (t : 2*slope S+10 ≤ b) :
    16*(q:ℤ) ≤ 2^(top S b)*2^(root S b) ∧
    48*(q:ℤ)*2^(base S b) < ((2:ℤ)^(root S b))^2 := by
  have e : (q:ℤ) ≤ (2:ℤ)^(3*b^2+b) := by exact_mod_cast u
  have y := width t
  rw [add_mul,mul_assoc] at y
  unfold base top root
  simp only [add_mul,one_mul,mul_assoc]
  constructor
  · apply (mul_le_mul (by decide : (16:ℤ) ≤ 2^4) e (by positivity) (by positivity)).trans
    rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  rw [← mul_assoc]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul (by decide : (48:ℤ) ≤ 2^6) e (by positivity) (by positivity)) (by positivity))
  rw [← pow_add,← pow_add,← pow_mul]
  exact pow_lt_pow_right₀ (by decide) (by omega)

theorem spread (p : 0 < q) (l : 2^(3*b^2) ≤ q) (u : q ≤ 2^(3*b^2+b))
    (t : 2*slope S+10 ≤ b) (z : Limited q U ((2:ℤ)^(root S b))) (nz : v ≠ 0)
    (d : (q:ℤ) ∣ 3*polar v U) : (2:ℤ)^(base S b) < sz v := by
  obtain ⟨X,y⟩ := minimum p U
  have c := smallest_lower p y (by positivity) (low l) z
  have k : (q:ℤ) ∣ polar ((3:ℤ) • v) U := by
    rwa [show polar ((3:ℤ) • v) U=3*polar v U by simp [polar];ring]
  have x := y.2.2 _ k (smul_ne_zero (by decide : (3:ℤ) ≠ 0) nz)
  rw [sc_sz,abs_of_pos (by decide : (0:ℤ) < 3)] at x
  apply lt_of_mul_lt_mul_left _ (show (0:ℤ) ≤ 48*q by positivity)
  exact (high u t).2.trans_le (c.trans ((mul_le_mul_of_nonneg_left x
    (by positivity : (0:ℤ) ≤ 16*q)).trans_eq (by ring)))

#print axioms high
#print axioms spread
end
end Swell

end ThreeCubesResearch.QC

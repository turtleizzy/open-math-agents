import Dec30QCSwellTriple

/-! The lower bounds give multiplicative estimates at every divisor of a supported modulus. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem push_normal (x : Near d 1 U V) (y : Track d 1 W U) (r : ℕ) :
    Track (d*r) 1 ((r:ℤ) • W) V := by
  have h := y.transfer x.symm le_rfl
  unfold Track
  rw [cross_smul]
  apply Near.of_dvd
  intro i
  have t := Near.dvd h i
  rw [pow_one,Pi.zero_apply,sub_zero] at t
  rw [pow_one,Pi.zero_apply,sub_zero,Pi.smul_apply,smul_eq_mul,Nat.cast_mul,mul_comm (d:ℤ)]
  exact mul_dvd_mul_left _ t

theorem push_tangent (x : Near d 1 U V) (y : (d:ℤ) ∣ 3*polar W U) (r : ℕ) :
    (↑(d*r:ℕ):ℤ) ∣ 3*polar ((r:ℤ) • W) V := by
  have t := ((x.polar W).mul_left 3).dvd
  rw [pow_one] at t
  have k := (dvd_sub_left y).mp t
  rw [show 3*polar ((r:ℤ) • W) V=(r:ℤ)*(3*polar W V) by simp [polar];ring,
    Nat.cast_mul,mul_comm (d:ℤ)]
  exact mul_dvd_mul_left _ k

structure Bounds (S : Finset ℕ) (b d : ℕ) (X : Vec) : Prop where
  normal : ∀ v, v ≠ 0 → Track d 1 v X →
    (d:ℤ)*2^(root S b) < 2^(3*b^2+b)*sz v
  tangent : ∀ v, v ≠ 0 → (d:ℤ) ∣ 3*polar v X →
    (d:ℤ)*2^(base S b) < 2^(3*b^2+b)*sz v

theorem Balanced.reduce (e : Balanced S b q V) (x : Near d 1 U V) (l : d ∣ q)
    (p : 0 < q) (u : q ≤ 2^(3*b^2+b)) :
    Bounds S b d U := by
  have dp : (0:ℤ) < d := by exact_mod_cast Nat.pos_of_dvd_of_pos l p
  obtain ⟨r,rfl⟩ := l
  have rp : (0:ℤ) < r := by exact_mod_cast Nat.pos_of_dvd_of_pos (dvd_mul_left ..) p
  have m (v : Vec) (i : ℕ) (k : (2:ℤ)^i < sz ((r:ℤ) • v)) :
      (d:ℤ)*2^i < 2^(3*b^2+b)*sz v := by
    have t : (d:ℤ)*r ≤ 2^(3*b^2+b) := by exact_mod_cast u
    rw [sc_sz,abs_of_pos rp] at k
    exact (mul_lt_mul_of_pos_left k dp).trans_le (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right t (sz_nonneg _))
  exact ⟨fun v z g => m _ _ (e.normal _ (smul_ne_zero rp.ne' z) (push_normal x g r)),
    fun v z g => m _ _ (e.tangent _ (smul_ne_zero rp.ne' z) (push_tangent x g r))⟩

#print axioms push_normal
#print axioms push_tangent
#print axioms Balanced.reduce
end
end Swell

end ThreeCubesResearch.QC

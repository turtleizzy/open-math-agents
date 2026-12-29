import Dec29DyadicCountPlane

/-! For all but the initial O(bK) indices each small representative gives an exact plane point. -/
namespace ThreeCubesResearch.DyadicCount

open Stride
open QuadLift (Box)

variable {n D : ℤ} {A W : Vec} {T : ℕ → Vec} {b H K j : ℕ}

theorem Small.fit (z : Small T b K j) (r : Row n T) (l : Limit n D A T)
    (bp : 0< b) (kp : 0< K) (hp : 0< H) (a : Box H A) (d : |D|≤ H)
    (e : A-D • T (2^j*b)=(2:ℤ)^j • W) :
    Box (↑(2*H*K:ℕ)*(b:ℤ)) W ∧ (18*H^3*b*K≤ j → polar W A=0) := by
  have v : Box ((2:ℤ)^j*↑(b*K:ℕ)) (T (2^j*b)) := by
    unfold Small at z
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using z
  have u : (1:ℤ)≤↑(b*K:ℕ) := by exact_mod_cast Nat.mul_pos bp kp
  have g := box_residual (by positivity) u (by positivity) a d v e
  refine ⟨?_,?_⟩
  · rw [show (↑(2*H*K:ℕ):ℤ)*b=2*H*↑(b*K:ℕ) by push_cast;ring]
    exact g
  intro j0
  have q := r.precise (2^j*b) (by positivity)
  have t : (2:ℤ)^j ∣ 3*polar W A := by
    apply tangency (by positivity) l.level _ e
    apply dvd_trans _ q
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
  have c := box_polar a g
  have y : 18*(H:ℤ)^3*↑(b*K:ℕ) < (2:ℤ)^j := by
    rw [Nat.cast_mul,←mul_assoc]
    exact_mod_cast j0.trans_lt Nat.lt_two_pow_self
  by_contra p
  exact (c.trans_lt y).not_ge
    (Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by decide) p)) ((dvd_abs ..).mpr t))

#print axioms Small.fit

end ThreeCubesResearch.DyadicCount

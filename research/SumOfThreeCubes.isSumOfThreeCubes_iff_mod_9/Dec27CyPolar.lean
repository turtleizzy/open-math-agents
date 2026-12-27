import Dec27CyDepth

/-! The trace of a product with a norm adjugate at three. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

variable {n : ℤ} {A B C U V W : Vec ℤ}

def polar (n l : ℤ) (A U : Vec ℤ) := sc l (mul n A (adj n U))

theorem polar_norm (n l : ℤ) (A U : Vec ℤ) :
    N n (polar n l A U)= (l*N n A)*(l*N n U)^2 := by
  rw [polar,norm_sc,NormGrid.norm_mul]
  have e : N n (adj n U)=(N n U)^2 := by unfold N adj;ring
  rw [e]
  ring

theorem Once.step {x z s : ℤ} (h : Once n)
    (hu : ¬3∣z) (e : 3*z*N n A= -x*s^3)
    {k : ℕ} (hs : 3^k∣s) : 3^k∣A.r := by
  apply h.coeff k
  have hc : IsCoprime (3:ℤ) z := Int.prime_three.coprime_iff_not_dvd.mpr hu
  apply (hc.pow_left (m:=k) |>.pow_left (m:=3)).dvd_of_dvd_mul_right
  rw [show 3*N n A*z=3*z*N n A by ring,e]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hs _) _

theorem Once.forbid {x y z s : ℤ} (h : Once n) (hu : ¬3∣z)
    (f : 3*z*N n A= -x*s^3) (g : 3*z*N n B= -y*s^3)
    (l : 3*A.r+3*B.r=2*s) : s=0 := by
  have all : ∀ k : ℕ, 3^k∣s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have c := (Int.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬(3:ℤ)∣2))
      apply c.pow_left.dvd_of_dvd_mul_left
      rw [←l,pow_succ']
      exact dvd_add (mul_dvd_mul (dvd_refl _) (h.step hu f ih))
        (mul_dvd_mul (dvd_refl _) (h.step hu g ih))
  by_contra hs
  have l1 := Int.le_of_dvd (abs_pos.mpr hs) ((dvd_abs _ _).mpr (all s.natAbs))
  have l2 : (s.natAbs:ℤ) < 3^s.natAbs := by
    exact_mod_cast Nat.lt_pow_self (by decide : (1:ℕ)<3) (n:=s.natAbs)
  rw [Int.natCast_natAbs] at l2
  exact l2.not_ge l1

#print axioms Once.forbid

end
end ThreeCubesResearch.CycleMatrix

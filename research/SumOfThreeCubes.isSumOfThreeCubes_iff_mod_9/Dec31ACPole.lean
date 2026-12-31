import Dec31ACTest

/-! One test at p suffices for every power of p in the recovered denominator. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

open FX.Mesh
variable {p q r h b₀ : ℕ} {U : Vec}

theorem Center.coeff (z : Center R n s X A D) (h : 2 ≤ R) (i : Fin 3) :
    Cost R 2708 (Block.coeff A i) := by
  have c := z.nums.cube_size h
  have t (j : Fin 3) := c.minus ((z.nums j).pow 3) h
  exact (c.mul (t (i+1))).mul (t (i+2))

theorem Center.cost (z : Center R n s X A D) (h : 2 ≤ R) (i : Fin 3)
    (pd : (p:ℤ)^r ∣ D) :
    |Block.coeff A i| * (p:ℤ)^(r*5) ≤ R^5000 := by
  have e : Cost R 300 ((p:ℤ)^r) :=
    (le_trans (Int.le_of_dvd (abs_pos.mpr z.nz) ((dvd_abs _ _).mpr ((abs_dvd _ _).mpr pd))) z.den)
  have t := ((z.coeff h i).mul (e.pow 5)).raise h (by decide : 2708+300*5 ≤ 5000)
  unfold Cost at t
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ ((p:ℤ)^r)^5),←pow_mul] at t
  exact t

theorem Test.remove (f : Test R n s X (p^k) Y W a) (z : Center R n s X A D)
    (h : 2 ≤ R) (l : R^50303 < (s:ℤ)) (hn : ¬ Represented n)
    (hp : p.Prime) (pd : (p:ℤ)^r ∣ D) (i : Fin 3) :
    (p:ℤ)^r ∣ A i := by
  obtain ⟨j,d⟩ := exists_coord f.nz
  have v : (p:ℤ)^k ∣ W j * Block.coeff A i * (A i - D*Y i)^5 := by
    simpa only [Nat.cast_pow] using f.fifth z h l j i
  have b : |W j * Block.coeff A i| * (p:ℤ)^(r*5) < (p:ℤ)^k := by
    rw [abs_mul,mul_assoc]
    calc
      _ ≤ |W j| * R^5000 := mul_le_mul_of_nonneg_left (z.cost h i pd) (abs_nonneg _)
      _ ≤ sz W * R^5000 := mul_le_mul_of_nonneg_right (coord _ _) (by positivity)
      _ < _ := by rw [mul_comm];simpa only [Nat.cast_pow] using f.tiny
  have e := Block.cancel hp v (mul_ne_zero d (Block.coeff_ne hn z.nz z.eqn i)) b
  rw [pow_mul,IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (5:ℕ)≠0)] at e
  exact (dvd_sub_left (dvd_mul_of_dvd_left pd (Y i))).mp e

#print axioms Test.remove

end
end ThreeCubesResearch.AC

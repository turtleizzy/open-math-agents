import Dec30HAPower

/-! A scale between two pole powers, with a common divisor of comparable size at neighboring points. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice LC
variable {X Y U V R : Vec} {t : ℤ}
open Grid
variable {p : Table} {L : ℕ}

theorem pole_block (v : Primes 1 p) (u : ∀ s ∈ corners 1,p s ∣ D.natAbs)
    (L : ℕ) (x y : Point) : Cut D (block 1 L p x y) 1 (block 1 L p x y) := by
  let e s := Nat.log (p s) (2^(weight 1 L x y s))
  refine ⟨one_mul _,Nat.one_pos,v.pos L x y,⟨0,1,by simp⟩,∑ s ∈ corners 1,e s,?_⟩
  rw [Int.natCast_dvd,Int.natAbs_pow,←prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd
  intro s a
  exact pow_dvd_pow_of_dvd (u s a) (e s)

theorem dyadic_step (v : 0 < q) : ∃ L : ℕ,q ≤ 2^L ∧ 2^L ≤ 2*q := by
  refine ⟨Nat.log 2 q + 1,(Nat.lt_pow_succ_log_self (by decide) q).le,?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ v.ne')

theorem small_edge {K H : ℤ} (v : 0 < K) (c : 0 < C) (u : 1 ≤ H)
    (s : 0 < E) (w : 16*C*H^4*E^2 < K^3) (l : K ≤ H*D) :
    4*C*(1+E)^2 < D*D^2 := by
  have e : (1+E)^2 ≤ 4*E^2 := by nlinarith
  have b := mul_le_mul_of_nonneg_left e (show (0:ℤ) ≤ 4*C*H^4 by positivity)
  have a := pow_le_pow_left₀ v.le l 3
  rw [mul_pow] at a
  have y : 4*C*(1+E)^2*H^4 < D*D^2*H^3 := by linarith only [w,b,a]
  have x := pow_le_pow_right₀ u (show (3:ℕ) ≤ 4 by decide)
  exact lt_of_mul_lt_mul_right ((mul_le_mul_of_nonneg_left x (by positivity)).trans_lt y) (by positivity)

theorem large_joint {K H : ℤ} (v : 1 ≤ K) (c : 0 < C) (s : 0 < E)
    (j : (a:ℤ)^2*(b:ℤ)^2 ≤ C*(1+E)^2)
    (w : 16*C*H^4*E^2 < K^3) (l : K ≤ H*a) (t : K ≤ H*b) (u : 1 ≤ H) : False := by
  have e : (1+E)^2 ≤ 4*E^2 := by nlinarith
  have p := mul_le_mul (pow_le_pow_left₀ (by positivity) l 2)
    (pow_le_pow_left₀ (by positivity) t 2) (by positivity) (by positivity)
  rw [←pow_add,mul_pow,mul_pow,mul_mul_mul_comm,←pow_add] at p
  have x := j.trans (mul_le_mul_of_nonneg_left e c.le)
  have z := p.trans (mul_le_mul_of_nonneg_left x (by positivity))
  have y := pow_le_pow_right₀ v (show (3:ℕ) ≤ 2+2 by decide)
  norm_num at y z
  linarith only [w,y,z,pow_pos (zero_lt_one.trans_le v) 3]

#print axioms pole_block
#print axioms small_edge
#print axioms large_joint

end
end ThreeCubesResearch.HA

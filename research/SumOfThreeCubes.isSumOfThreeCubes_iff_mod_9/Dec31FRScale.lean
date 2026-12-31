import Dec31FRChild

/-! Constants for a central modulus and one multiplier per prime. -/
namespace ThreeCubesResearch.FR

open Stride XS FX.Mesh
set_option maxHeartbeats 900000

structure Scale (n H : ℤ) (M Q : ℕ) : Prop where
  frame : Frame M
  nonneg : 0 ≤ H
  budget : 100*(|n|+1)*(H+1) ≤ (M:ℤ)
  lo : M^16 ≤ Q
  hi : Q ≤ 2*M^16

variable {p Q M : ℕ} {n H : ℤ} {X U V : Vec}

theorem Scale.big (s : Scale n H M Q) : 100 ≤ (M:ℤ) := by
  nlinarith only [s.budget,abs_nonneg n,s.nonneg,mul_nonneg (abs_nonneg n) s.nonneg]

theorem Scale.nl (s : Scale n H M Q) : |n| ≤ (M:ℤ) := by
  nlinarith only [s.budget,abs_nonneg n,s.nonneg,mul_nonneg (abs_nonneg n) s.nonneg]

theorem Scale.hl (s : Scale n H M Q) : H ≤ (M:ℤ) := by
  nlinarith only [s.budget,abs_nonneg n,s.nonneg,mul_nonneg (abs_nonneg n) s.nonneg]

theorem Scale.nn (s : Scale n H M Q) : 2*H^2 ≤ (M:ℤ)^2 := by
  have a : 2*H ≤ (M:ℤ) := by
    nlinarith only [s.budget,abs_nonneg n,s.nonneg,mul_nonneg (abs_nonneg n) s.nonneg]
  rw [sq,sq,←mul_assoc]
  exact mul_le_mul a s.hl s.nonneg (Int.natCast_nonneg _)

theorem Scale.room (s : Scale n H M Q) (hp : p.Prime) (lp : p ≤ M) :
    324*|n| * H^3*((Q*(high M p)^2:ℕ):ℤ) < (Q:ℤ)^2 := by
  have ql : (M:ℤ)^16 ≤ (Q:ℤ) := by exact_mod_cast s.lo
  have g : ((high M p):ℤ) ≤ (M:ℤ)^4 := by exact_mod_cast (high_bounds hp lp).2
  have t : 324 < (M:ℤ)^4 := by
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by decide) s.big 4)
    norm_num
  have m := s.big
  have h := s.nonneg
  have e : 0 < (Q:ℤ) := lt_of_lt_of_le (by positivity) ql
  rw [Nat.cast_mul,Nat.cast_pow]
  calc
    _ ≤ 324*(M:ℤ) * (M:ℤ)^3*((Q:ℤ)*((M:ℤ)^4)^2) := by
      have := s.hl
      have := s.nl
      gcongr
    _ < (M:ℤ)^4*(M:ℤ) * (M:ℤ)^3*((Q:ℤ)*((M:ℤ)^4)^2) := by gcongr
    _ = (M:ℤ)^16*(Q:ℤ) := by ring
    _ ≤ (Q:ℤ)^2 := by rw [sq]; gcongr

theorem Scale.alpha (s : Scale n H M Q) (x : Patch n H Q X U V) (i : Fin 3) :
    3 * |((3*n) • cross U V) i| ≤ (M:ℤ)^2 := by
  have d : 18*|n| * H ≤ (M:ℤ) := by
    nlinarith only [s.budget,abs_nonneg n,s.nonneg,mul_nonneg (abs_nonneg n) s.nonneg]
  have b := (coord _ i).trans x.norm
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<3)]
  calc
    _ ≤ 3 * (3 * |n| * (2 * H^2)) := by gcongr
    _ = 18*|n| * H * H := by ring
    _ ≤ (M:ℤ)^2 := by
      rw [sq]
      exact mul_le_mul d s.hl s.nonneg (Int.natCast_nonneg _)

theorem Scale.norm (s : Scale n H M Q) (x : Patch n H Q X U V) :
    |3*dot (cross U V) X| ≤ cap M := by
  have m := s.big
  have h := s.nonneg
  have u := s.hl
  have ql : (Q:ℤ) ≤ 2*(M:ℤ)^16 := by exact_mod_cast s.hi
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3)]
  calc
    _ ≤ 3 * (3 * sz (cross U V) * sz X) := by
      exact mul_le_mul_of_nonneg_left (Seven.dot_le _ _) (by decide)
    _ ≤ 3 * (3 * (2 * H^2) * (2 * (Q:ℤ) * H)) := by
      have := sz_nonneg X
      have := x.norm
      have := x.bound
      gcongr
    _ ≤ 3 * (3 * (2 * (M:ℤ)^2) * (2 * (2 * (M:ℤ)^16) * (M:ℤ))) := by gcongr
    _ = 72*(M:ℤ)^19 := by ring
    _ ≤ (M:ℤ)*(M:ℤ)^19 := by gcongr; omega
    _ = cap M := by unfold cap;ring

theorem Scale.den (s : Scale n H M Q) (x : Patch n H Q X U V) (nz : n ≠ 0) :
    3*dot (cross U V) X ≠ 0 := by
  intro h
  obtain ⟨i,k⟩ := exists_coord x.span
  have z := x.polarization.2 i
  rw [h,zero_mul,sub_zero] at z
  apply mul_ne_zero (mul_ne_zero (by decide : (3:ℤ)≠0) nz) k
  apply Int.eq_zero_of_abs_lt_dvd z
  have m := s.big
  have t : (M:ℤ)^2 < (M:ℤ)^16 :=
    pow_lt_pow_right₀ (by omega) (by decide : 2 < (16:ℕ))
  have b := s.alpha x i
  rw [Pi.smul_apply,smul_eq_mul] at b
  apply lt_of_le_of_lt _ (t.trans_le (by exact_mod_cast s.lo))
  linarith only [b,abs_nonneg (3*n*cross U V i)]

#print axioms Scale.room
#print axioms Scale.den

end ThreeCubesResearch.FR

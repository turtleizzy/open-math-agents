import Dec30QCSwellRound

/-! The first and last quadratic tests used to generate a primitive direction fit the rank-one interval. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def far (a : ℕ) := 100000000*a^2

theorem far_ge (p : 0 < a) : a ≤ far a :=
  (le_self_pow₀ p (by decide : (2:ℕ) ≠ 0)).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem spot_top (l : 120 ≤ k) (u : k ≤ far a) (m : 160000000000000000*G ≤ a) :
    3*(k*(G*(k+100)))+120*(G*(k+100)) ≤ a^5 := by
  have q : (3*k+120)*(G*(k+100)) ≤ 4*far a*(G*(2*far a)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
  rw [← mul_assoc 3 k,← add_mul]
  apply q.trans
  rw [show 4*far a*(G*(2*far a))=80000000000000000*G*a^4 by unfold far;ring,pow_succ' a 4]
  exact Nat.mul_le_mul_right _ (by omega)

set_option exponentiation.threshold 1500000 in
theorem spot (g : 1400000 ≤ G) (p : 120 ≤ a) (l : a ≤ k) (u : k ≤ far a)
    (m : 160000000000000000*G ≤ a) (x : Trial T S k (G*(k+100)) q V) :
    Spot T S a q V := by
  let b := G*(k+100)
  have bg : 1400000*a ≤ b := Nat.mul_le_mul g (by omega)
  have y : a^2 < 2^b := by
    apply (Nat.pow_lt_pow_left (Nat.lt_two_pow_self (n:=a)) (by decide : (2:ℕ) ≠ 0)).trans_le
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have z : a^2 < q :=
    (y.trans_le (Nat.pow_le_pow_right (by decide) (by omega : b ≤ 3*(k*b)+110*b))).trans_le x.low
  refine ⟨x.obs.support,z,x.high.trans (Nat.pow_le_pow_right (by decide)
    (spot_top (p.trans l) u m)),x.obs.nz,x.obs.line,?_⟩
  have v : (a:ℤ)^1400000 ≤ (2:ℤ)^b := by
    have t := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=a)).le 1400000
    rw [← pow_mul,mul_comm a] at t
    exact_mod_cast t.trans (Nat.pow_le_pow_right (by decide) bg)
  have vp := sz_pos x.obs.nz
  have h : sz V ≤ (2:ℤ)^(2*(k*b)) := x.obs.box.size
  rw [← pow_mul]
  apply (mul_le_mul v (pow_le_pow_left₀ vp.le h 3) (by positivity) (by positivity)).trans
  have low : (2:ℤ)^(3*(k*b)+110*b) ≤ q := by exact_mod_cast x.low
  apply le_trans _ (pow_le_pow_left₀ (by positivity) low 2)
  rw [← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by decide) (by omega)

#print axioms spot_top
#print axioms spot
end
end Swell

end ThreeCubesResearch.QC

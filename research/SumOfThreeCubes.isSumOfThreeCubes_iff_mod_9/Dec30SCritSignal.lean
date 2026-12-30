import Dec30QCSurgeRecurrence

/-! A weak gradient direction may be taken down to a large supported divisor.
Its height and original charge are estimated at the full modulus. -/
namespace ThreeCubesResearch.SCrit.Window
open Stride FX.Mesh DyadicCount RootBarrier SumOfThreeCubes Filter
open QC QC.Return QC.Band QC.Rim QC.Leap QC.Surge
variable {n K : ℤ} {T : ℕ → Vec} {S : Finset ℕ} {U V W X : Vec}
  {m p q a b c d h i j r s : ℕ}


structure Signal (T : ℕ → Vec) (S : Finset ℕ) (b q : ℕ) (V : Vec) : Prop where
  low : 2^(660*b) ≤ q
  high : q ≤ 2^(670*b)
  anchor : ∃ d, d ∣ q ∧ Supported S d ∧ 2^(650*b) ≤ d
  nz : V ≠ 0
  line : Seven.parallel q V (T q)
  tiny : ((b:ℤ)^2)^700000 * sz V^3 ≤ (q:ℤ)^2

theorem Signal.pos (x : Signal T S b q V) : 0 < q :=
  (Nat.two_pow_pos _).trans_le x.low

set_option exponentiation.threshold 710000 in
theorem Signal.box (x : Signal T S b q V) (bp : 0 < b) :
    Box 2 (447*b) V := by
  have y : (1:ℤ) ≤ b := by exact_mod_cast bp
  have h : (q:ℤ) ≤ (2:ℤ)^(670*b) := by exact_mod_cast x.high
  have z := sz_pos x.nz
  apply Box.of_size Nat.prime_two
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  apply (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_pow₀ y))).trans
    (x.tiny.trans ((pow_le_pow_left₀ (by positivity) h 2).trans ?_))
  push_cast
  rw [← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem Signal.down (x : Signal T S b q V) (row : Row n T) (bp : 0 < b) :
    ∃ d, Obs T S d (447*b) V ∧ 2^(650*b) ≤ d := by
  obtain ⟨d,h,u,l⟩ := x.anchor
  exact ⟨d,⟨u,x.nz,align x.line h (row.compatible _ _ u.pos x.pos h),x.box bp⟩,l⟩

set_option exponentiation.threshold 710000 in
theorem Signal.wave (x : Signal T S b q V) (lo : a < q) (hi : q ≤ 2^(a^3))
    (l : a ≤ b^2) : Patch.Wave T a q V := by
  refine ⟨lo,hi,x.line,?_⟩
  have h : (a:ℤ) ≤ (b:ℤ)^2 := by exact_mod_cast l
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _)
    (pow_nonneg (sz_nonneg _) _)).trans x.tiny

theorem Signal.pair (x : Signal T S b q V) (e : Start n T S 225 b) :
    Patch.Wave T b q V ∧ Patch.Wave T (b^2) q V := by
  have p := e.ready.pos
  have f : b ≤ b^2 := le_self_pow₀ p (by decide)
  have l := e.log.trans_le ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 2*b ≤ 660*b by omega)).trans x.low)
  have k : 670*b ≤ b^3 := by
    have t := e.ready.big
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (by omega)
  have t := x.high.trans (Nat.pow_le_pow_right (by decide) k)
  exact ⟨x.wave (f.trans_lt l) t f,
    x.wave l (t.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left f _))) le_rfl⟩

theorem Signal.late (x : Signal T S (b^2) q V) (e : Start n T S 225 b) :
    Patch.Wave T b q V := by
  have z : b ≤ b^2 := le_self_pow₀ e.ready.pos (by decide)
  have k : 670*b^2 ≤ b^3 := by
    rw [pow_succ' b 2]
    exact Nat.mul_le_mul_right _ (by have := e.ready.big; omega)
  exact x.wave ((show b ≤ 660*b^2 by omega).trans_lt (Nat.lt_two_pow_self.trans_le x.low))
    (x.high.trans (Nat.pow_le_pow_right (by decide) k))
    (z.trans (le_self_pow₀ (pow_pos e.ready.pos _) (by decide)))

#print axioms Signal.box
#print axioms Signal.down
#print axioms Signal.pair
#print axioms Signal.late

end ThreeCubesResearch.SCrit.Window

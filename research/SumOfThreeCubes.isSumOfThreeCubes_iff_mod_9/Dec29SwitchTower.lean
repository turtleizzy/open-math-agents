import Dec29SwitchChain

/-! Adjacent square-root vectors at powers of the same prime must eventually change direction. -/
namespace ThreeCubesResearch.Switch

open Stride RootBarrier

variable {n D : ℤ} {A : Vec} {E p b a : ℕ} {T : ℕ → Vec}
  {w : ℕ → ℕ}

theorem tower (f : Fixed n D A E T) (hp : p.Prime) (eb : b=p^a)
    (bp : 1< b) (N : ℕ) (up : ∀ k, 0< w k) (dv : ∀ k, (b^k)^592510∣w k)
    (rig : ∀ k, N≤ k → Rigid A (T (w k)) (b^k) ((b:ℤ)^296255)) : False := by
  have witness (k : ℕ) :
      ∃ r s : ℤ, (r≠0 ∨ s≠0) ∧ |r|≤↑((b^k)^296255:ℕ) ∧ |s|≤↑((b^k)^296255:ℕ)
        ∧ Lattice A (T (w k)) ((b^k)^592510) r s := by
    have d := square_grid ((b^k)^296255) (by positivity) A (T (w k))
    rw [←pow_add,show (296255:ℕ)+296255=592510 by decide] at d
    exact d
  choose r s nz l u lat using witness
  refine rigid_conflict f hp eb bp N up dv nz lat l u ?_ rig
  intro k h
  have z : (b^k)^592510 ∣ (b^(k+1))^592510 :=
    pow_dvd_pow_of_dvd (pow_dvd_pow b (by omega : k≤ k+1)) _
  have d := Lattice.down f (by positivity) (up _) (up k) (lat (k+1)) z (dv _) (dv k)
  apply (rig k h).line (lat k) d
  · apply (l k).trans
    rw [Nat.cast_pow]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by omega))
  · apply (u k).trans
    rw [Nat.cast_pow]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by omega))
  · apply (l (k+1)).trans
    rw [pow_succ' b k,Nat.cast_pow,Nat.cast_mul,mul_pow]
  · apply (u (k+1)).trans
    rw [pow_succ' b k,Nat.cast_pow,Nat.cast_mul,mul_pow]

#print axioms tower

end ThreeCubesResearch.Switch

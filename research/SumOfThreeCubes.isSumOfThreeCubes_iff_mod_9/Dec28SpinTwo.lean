import Dec28SpinRegular

/-! At two the determinant may have exactly one factor of two. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

variable {n : ℤ}

private theorem odd_unit {a : ℤ} (h : (a:ZMod 2)≠0) : (a:ZMod 2)=1 :=
  (by decide : ∀ t : ZMod 2, t≠0 → t=1) _ h

theorem clean_two (n : ℤ) (k : ℕ) :
    ∃ x y z : ℤ, Clean n (2^k) x y z := by
  by_cases h0 : (n:ZMod 2)=0
  · obtain ⟨x,hx,hd⟩ := CubicPatch.cube_smooth (n:=n-1-n^3) Nat.prime_two (by decide)
      (show (1:ZMod 2)≠0 by decide) (by simp [h0]) (k+2)
    norm_num at hd
    have hx' : (1:ℤ) ≡ x [ZMOD 2] := (ZMod.intCast_eq_intCast_iff ..).mp (by simp [hx])
    obtain ⟨i,hi⟩ := hx'.dvd
    obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h0
    have e : 4 ∣ x-1+n-2 := by
      obtain ⟨a,ha⟩ := dvd_trans (pow_dvd_pow (2:ℤ) (by omega : 2 ≤ k+2)) hd
      rw [show x=2*i+1 by omega,hj] at ha ⊢
      refine ⟨a-i-3*i^2-2*i^3+j-1-2*j^3,?_⟩
      linear_combination ha
    obtain ⟨b,hb⟩ := e
    have hu : IsCoprime (2^k) (2*b+1) := by
      apply unit_of_ne (p:=2)
      push_cast
      rw [show (2:ZMod 2)=0 by decide]
      simp
    obtain ⟨c,hc⟩ := inverse_mod hu
    refine ⟨x,1,n,?_,?_,c,?_⟩
    · apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd]
      have hd' := dvd_trans (pow_dvd_pow (2:ℤ) (by omega : k ≤ k+2)) hd
      rw [show source x 1 n - n=x^3-(n-1-n^3) by unfold source; ring]
      exact hd'
    · apply unit_of_ne (p:=2)
      simp [denominator,energy,hx,h0]
    · rw [show x-1+n=2*(2*b+1) by omega,mul_assoc]
      simpa using hc.mul_left 2
  exact cube_unit Nat.prime_two (by decide) k (show (1:ZMod 2)≠0 by decide)
    (by rw [odd_unit h0,one_pow])

end ThreeCubesResearch.Spin

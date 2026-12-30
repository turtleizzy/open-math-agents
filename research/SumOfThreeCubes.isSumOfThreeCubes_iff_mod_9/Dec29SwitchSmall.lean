import Dec29SwitchLarge

/-! The homogeneous alternative forces the multiplier to be concentrated at the exceptional primes. -/
namespace ThreeCubesResearch.Switch

open Stride RootBarrier Block

variable {A W : Vec} {X E : ℕ} {K C m j z : ℤ}

theorem label (f : Avoid A W E X K) (t : Enough E K C) (e : 0< E) (x : E≤ X)
    (nz : m≠0 ∨ j≠0) (h : Mark A W (X^592510) m j z)
    (l : |m|≤ C*(X:ℤ)^296255) (u : |j|≤ C*(X:ℤ)^296255) :
    Label E X z := by
  have xp : 0<(X:ℤ) := by omega
  have ep : 0<(E:ℤ) := by omega
  rcases split_step (by positivity : 0<(X:ℤ)^592510)
    (by positivity : 0<(X:ℤ)^174990) ep ((X:ℤ)^121265) z with s|a
  · obtain ⟨G,k,g,b,d,short⟩ := s
    have eq : (G.toNat:ℤ)=G := Int.toNat_of_nonneg g.le
    have mlt : (E:ℤ)*C≤ K :=
      (mul_le_mul_of_nonneg_right (by omega : (E:ℤ)≤1+2*E)
        (show 0≤ C by have := t.c;omega)).trans t.high
    have ss : |k|≤(X:ℤ)^417520 := by
      apply le_of_mul_le_mul_left _ (pow_pos xp 174990)
      rw [←pow_add]
      exact short
    refine ⟨G.toNat,k,⟨by omega,?_⟩,?_,ss.trans (pow_le_pow_right₀ (by omega) (by decide)),by rw [eq];exact d⟩
    · apply Int.ofNat_le.mp
      rw [eq,Nat.cast_pow,pow_succ']
      exact b.trans (mul_le_mul_of_nonneg_right (by omega) (by positivity))
    · intro q c dv
      by_contra! gt
      have dg : (q:ℤ)∣G := eq ▸ Int.natCast_dvd_natCast.mpr dv
      have a : 1≤ K := by have := t.lo;omega
      exact f nz h (u:=417520) (by decide) (by decide) c gt.le dg g d
        (times_scale xp b l g.le mlt) (times_scale xp b u g.le mlt)
        (ss.trans (le_mul_of_one_le_left (by positivity) a))
  · obtain ⟨r,k,lo,hi,d,s⟩ := a
    exact (large f t e (e.trans_le x) nz h l u lo hi d s).elim

#print axioms label

end ThreeCubesResearch.Switch

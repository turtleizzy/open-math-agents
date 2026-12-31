import Dec30CBTurnBase

/-! A primitive cubic norm vanishing modulo a prime detects a cube in that residue field. -/
namespace ThreeCubesResearch.VT.NTest

open NX.Toric Bridge.Turn

set_option maxHeartbeats 1800000

def N {R : Type*} [CommRing R] (a b c z : R) :=
  a^3 + b^3*z + c^3*z^2 - 3*a*b*c*z

theorem ratio {K : Type*} [Field K] {a b c z : K}
    (h : N a b c z=0) (g : a≠0 ∨ b≠0 ∨ c≠0) : ∃ x : K, x^3=z := by
  unfold N at h
  have v : (c^2*z-a*b)^3=z*(b^2-a*c)^3 := by
    linear_combination (c^3*z-b^3)*h
  by_cases d : b^2-a*c=0
  · have e : c^2*z-a*b=0 := by
      by_contra ne
      exact pow_ne_zero 3 ne (by rw [v,d];ring)
    have cn : c≠0 := by
      intro l
      have bn : b=0 := by
        by_contra ne
        exact pow_ne_zero 2 ne (by simpa [l] using d)
      have an : a=0 := by
        by_contra ne
        exact pow_ne_zero 3 ne (by simpa [bn,l] using h)
      simp [an,bn,l] at g
    refine ⟨b/c,?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero _ cn)]
    linear_combination b*d-c*e
  exact ⟨(c^2*z-a*b)/(b^2-a*c),by rw [div_pow,div_eq_iff (pow_ne_zero _ d),v]⟩

variable {w z a b c : ℤ}

theorem prime_local {p : ℕ} [hp : Fact p.Prime] (t : IsCoprime 3 (p:ℤ))
    (u : IsCoprime z (p:ℤ)) (q : (p:ℤ)∣N a b c z)
    (r : ¬((p:ℤ)∣a ∧ (p:ℤ)∣b ∧ (p:ℤ)∣c)) : Local (p:ℤ) z := by
  have m : N (a:ZMod p) (b:ZMod p) (c:ZMod p) (z:ZMod p)=0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr q
    unfold N at h ⊢
    push_cast at h
    exact h
  have e : (a:ZMod p)≠0 ∨ (b:ZMod p)≠0 ∨ (c:ZMod p)≠0 := by
    simp only [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    tauto
  obtain ⟨x,g⟩ := ratio m e
  refine CubeMod.lift ?_ t u
  refine ⟨x.val,(ZMod.intCast_eq_intCast_iff _ _ _).mp ?_⟩
  push_cast
  rwa [ZMod.natCast_zmod_val]

theorem local_norm (wn : w≠0) (t : IsCoprime 3 w) (u : IsCoprime z w)
    (q : w∣N a b c z)
    (r : ∀ p : ℕ, p.Prime → (p:ℤ)∣w → ¬((p:ℤ)∣a ∧ (p:ℤ)∣b ∧ (p:ℤ)∣c)) :
    Local w z := by
  have h : ∀ m : ℕ, m≠0 → (m:ℤ)∣w → Local (m:ℤ) z := by
    refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
    · intro p k hp hk _ y
      let : Fact p.Prime := ⟨hp⟩
      rw [Nat.cast_pow] at y ⊢
      have i : (p:ℤ)∣w := (dvd_pow_self _ hk.ne').trans y
      have g := prime_local (t.of_isCoprime_of_dvd_right i)
        (u.of_isCoprime_of_dvd_right i) (i.trans q) (r p hp i)
      intro l
      rw [←pow_mul]
      exact g _
    · exact fun e => (e rfl).elim
    · intro _ _ l
      exact ⟨0,by simp⟩
    intro n m v s l i j _ b
    rw [Nat.cast_mul] at b ⊢
    exact (i (by omega) (dvd_of_mul_right_dvd b)).crt
      (j (by omega) (dvd_of_mul_left_dvd b))
      (Int.isCoprime_iff_nat_coprime.mpr (by simpa using l))
  exact (h w.natAbs (Int.natAbs_ne_zero.mpr wn) (Int.natAbs_dvd.mpr (dvd_refl _))).lower
    (Int.dvd_natAbs.mpr (dvd_refl _))

#print axioms ratio
#print axioms local_norm

end ThreeCubesResearch.VT.NTest

import Dec28SpinRegular

/-! The local determinant is a unit at all primes greater than three after ordering the triple. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

variable {p : ℕ} {n : ℤ}

theorem clean_odd (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hp : p.Prime) (nt : p≠2) (np : p≠3) {k : ℕ} (hk : 0<k) :
    ∃ x y z : ℤ, Clean n ((p:ℤ)^k) x y z := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h0 : (n:ZMod p)=0
  · exact clean_zero hp np nt k h0
  by_cases hc : ∃ a : ZMod p, a^3=n
  · obtain ⟨a,ha⟩ := hc
    have na : a≠0 := by rintro rfl; exact h0 (by simpa using ha.symm)
    exact cube_unit hp np k na ha
  obtain ⟨x,y,z,_,h⟩ := CubicPatch.local_row hn hp 2 k
  have h' : source x y z ≡ n [ZMOD (p:ℤ)^k] := h
  by_cases e1 : (x:ZMod p)-y+z=0
  · by_cases e2 : (y:ZMod p)-x+z=0
    · have e3 : (x:ZMod p)-z+y≠0 := by
        intro e
        have h2 : (2:ZMod p)≠0 := by
          rw [Ne,← Nat.cast_ofNat (n:=2),ZMod.natCast_eq_zero_iff,
            Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
          exact nt
        have hx : (x:ZMod p)=0 := by apply mul_left_cancel₀ h2; linear_combination e1+e
        have hy : (y:ZMod p)=0 := by apply mul_left_cancel₀ h2; linear_combination e2+e
        have hz : (z:ZMod p)=0 := by apply mul_left_cancel₀ h2; linear_combination e1+e2
        have g := (ZMod.intCast_eq_intCast_iff ..).mpr (h.of_dvd (dvd_pow_self (p:ℤ) hk.ne'))
        exact h0 (by simpa [hx,hy,hz] using g.symm)
      exact ⟨x,z,y,regular_of_noncube hp hk
        (by rwa [show source x z y=source x y z by unfold source; ring]) hc e3⟩
    exact ⟨y,x,z,regular_of_noncube hp hk
      (by rwa [show source y x z=source x y z by unfold source; ring]) hc e2⟩
  exact ⟨x,y,z,regular_of_noncube hp hk h' hc e1⟩

end ThreeCubesResearch.Spin

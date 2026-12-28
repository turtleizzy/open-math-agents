import Dec28SixMarked

/-! The primes that divide the original level away from two and three. -/
namespace ThreeCubesResearch.Sixth

variable {n j : ℤ} {p : ℕ}

theorem K_axis (h : (p:ℤ)∣252*n) : (K n j:ZMod p) = -2 := by
  simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr (axis (j:=j) h).2.2

theorem at_original (h : Good n) (hp : p.Prime) (hs : 5≤p) (d : (p:ℤ)∣n) (k : ℕ) :
    At n j p k := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := h.2.2.2 p hp hs d
  have hg : (p:ℤ)∣252*n := dvd_mul_of_dvd_right d _
  have hv : ((n-K n j:ℤ):ZMod p)=2 := by
    rw [Int.cast_sub,K_axis hg,(ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr d]
    ring
  obtain ⟨n2,n3⟩ := CRSplit.prime_two_three hp (by omega)
  have nu : ¬(p:ℤ)∣n-K n j := fun dv =>
    n2 (hv.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr dv))
  have h3 : ¬(p:ℤ)∣3 := fun dv => n3 (by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr dv)
  obtain ⟨m,hm,_⟩ := simple_cube (a:=1) (x:=x) hp h3 nu (by rw [hv,hx];simp) k
  apply use_form (c:=1) (m:=m) hp (no_B hp hg) k
  · convert hm.add_right (K n j) using 1
    · unfold form;ring
    ring
  exact fun _ f => (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one f)

#print axioms at_original

end ThreeCubesResearch.Sixth

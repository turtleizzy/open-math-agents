import Dec28SixMarked

/-! Removing exactly one factor of two when the level is even. -/
namespace ThreeCubesResearch.Sixth

variable {n j : ℤ}

theorem at_two (h : Good n) (k : ℕ) : At n j 2 k := by
  have hb : ¬ (↑(2:ℕ):ℤ)∣B n j := no_B Nat.prime_two (dvd_mul_of_dvd_left (by decide) _)
  by_cases even : 2∣n
  · obtain ⟨u,hu⟩ := even
    have nu : ¬2∣u := by have := h.2.1;omega
    let f := coeff (A n j) (B n j)
    have hf : ¬2∣f := by
      have e := (axis (j:=j) (show (4:ℤ)∣252*n from dvd_mul_of_dvd_left (by decide) _)).2.2.dvd
      change 4∣ -2-2*f at e
      omega
    have e : (f:ZMod 2)*1^3=u := by
      have he : f ≡ u [ZMOD ↑(2:ℕ)] := by unfold Int.ModEq;norm_num;omega
      simpa using (ZMod.intCast_eq_intCast_iff f u 2).mpr he
    obtain ⟨c,hc,uc⟩ := simple_cube Nat.prime_two (by decide) (by simpa using nu) e k
    apply use_form (c:=c) (m:=0) Nat.prime_two hb k _ (fun _ => uc)
    convert hc.mul_left 2 using 1
    · unfold form K f;ring
  obtain ⟨m,hm⟩ := Compress.odd_cube even k
  apply use_form (c:=0) (m:=m) Nat.prime_two hb k
  · simpa [form] using hm
  intro d
  exact (even (by simpa using d)).elim

#print axioms at_two

end ThreeCubesResearch.Sixth

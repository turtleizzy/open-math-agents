import Dec28CompressPrime

/-! The family covers every congruence at 21, which has a triple outside the family. -/
namespace ThreeCubesResearch.Compress

open SumOfThreeCubes

theorem seven (b c : ℤ) : 7∣b^3-2*c^3 → 343∣b^3-2*c^3 := by
  intro dv
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr dv
  push_cast at e
  obtain ⟨x,y⟩ := (by decide : ∀ x y : ZMod 7, x^3-2*y^3=0 → x=0 ∧ y=0) b c e
  obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp x
  obtain ⟨s,hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp y
  exact ⟨r^3-2*s^3,by rw [hr,hs];ring⟩

theorem miss_21 (a b j c : ℤ) (e : 6*c=A a b j) : value a b j c ≠ 21 := by
  intro r
  by_cases h : v a b j=0
  · simp [value,L,h] at r
    have d := seven b c (by rw [r];decide)
    rw [r] at d
    exact (by decide : ¬(343:ℤ)∣21) d
  have hp : Prime (7:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
  exact not_prime_power e h (by rw [r];decide) (by rw [r];decide) hp 1 (by rw [r];decide)

theorem separation :
    IsSumOfThreeCubes (21:ℤ) ∧ AllClasses 21 ∧
      ¬∃ a b j c : ℤ, 6*c=A a b j ∧ value a b j c=21 := by
  refine ⟨⟨16,-14,-11,by decide⟩,(allClasses_iff _).mpr (by decide),?_⟩
  rintro ⟨a,b,j,c,e,r⟩
  exact miss_21 a b j c e r

#print axioms separation

end ThreeCubesResearch.Compress

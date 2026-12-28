import Dec27GEOrbitMarks

/-! Recovering two coordinates, preserving the exact pair sum. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit

theorem exact_pair {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    {n x p D : R} (hp : p≠0) (level : 3*p*D=4*n-4*x^3-p^3) (dvd : 4∣p^2-D)
    (rad : ∀ t : R, 2∣t^2 → 2∣t) :
    IsSquare D ↔ ∃ y z : R, y+z=p ∧ x^3+y^3+z^3=n := by
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨w,e⟩
    obtain ⟨v,d⟩ := dvd
    obtain ⟨y,hy⟩ := rad (p+w) ⟨p^2+p*w-2*v, by linear_combination -d-e⟩
    have sq : D=(2*y-p)^2 := by rw [←hy];convert e using 1;ring
    refine ⟨y,p-y,by ring,?_⟩
    apply mul_left_cancel₀ (show (4:R)≠0 by norm_num)
    linear_combination level-3*p*sq
  · rintro ⟨y,z,rfl,e⟩
    refine ⟨y-z,?_⟩
    apply mul_left_cancel₀ (mul_ne_zero (show (3:R)≠0 by norm_num) hp)
    linear_combination level-4*e

theorem padic_parity (q : ℕ) [Fact q.Prime] (t : ℤ_[q]) (h : 2∣t^2) : 2∣t := by
  have pr : q.Prime := Fact.out
  by_cases e : q=2
  · subst q
    exact (show Prime (2:ℤ_[2]) by simpa using (PadicInt.prime_p (p:=2))).dvd_of_dvd_pow h
  have lt : 2<q := lt_of_le_of_ne pr.two_le (Ne.symm e)
  have cp : q.Coprime 2 := pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) lt)
  have unit : IsUnit (2:ℤ_[q]) := by
    simpa using PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr cp)
  exact unit.dvd

theorem lift {n x p D : ℤ} (hp : p≠0) (level : 3*p*D=4*n-4*x^3-p^3) (dvd : 4∣p^2-D)
    {R : Type} [CommRing R] [IsDomain R] [CharZero R] (rad : ∀ t : R, 2∣t^2 → 2∣t) :
    IsSquare (D:R) ↔ ∃ y z : R, y+z=(p:R) ∧ (x:R)^3+y^3+z^3=(n:R) := by
  apply exact_pair (by exact_mod_cast hp) (by exact_mod_cast level) _ rad
  obtain ⟨v,d⟩ := dvd
  exact ⟨(v:R),by exact_mod_cast d⟩

#print axioms exact_pair
#print axioms padic_parity
#print axioms lift
end ThreeCubesResearch.GURec.State.Shift.Orbit

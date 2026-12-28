import Dec27IDRadialFactor

/-! The full fresh contribution to the denominators is the product of
pairwise coprime Pell factors, locally away from two and three. -/
namespace ThreeCubesResearch.ID.Radial
open CubicPath

def Rates.factors (R : Rates) : ℕ → ℤ
  | 0 => 1
  | i+1 => R.factors i * D (R.m i) (R.l i)

variable {p : ℕ} [Fact p.Prime] {n : ℤ}

private theorem earlier (R : Rates) (h2 : ¬ (p:ℤ)∣2) (h3 : ¬ (p:ℤ)∣3)
    {i j : ℕ} (hij : i<j) (hj : (p:ℤ)∣R.l j) :
    ¬ (p:ℤ)∣R.factors i := by
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  induction i with
  | zero => simpa [Rates.factors,isUnit_iff_dvd_one] using pr.not_isUnit
  | succ i ih =>
    rw [Rates.factors]
    intro h
    rcases pr.dvd_mul.mp h with h|h
    · exact ih (by omega) h
    · have ht : (p:ℤ)∣R.l (i+1) := by
        rw [R.nl]
        exact dvd_pow h (by decide : 2≠0)
      exact R.later pr h2 h3 ht hij hj

theorem Chain.factors (R : Chain n)
    (hn : ¬ ∃ t : ZMod p, (n:ZMod p)=t^3) (hp : ∀ i, Primitive p (R.P i))
    (h2 : ¬ (p:ℤ)∣2) (h3 : ¬ (p:ℤ)∣3) (h0 : ¬ (p:ℤ)∣R.P 1 3)
    (i r : ℕ) : (p:ℤ)^r∣R.P (i+1) 3 ↔ (p:ℤ)^r∣R.rates.factors i := by
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  induction i generalizing r with
  | zero =>
    rw [Rates.factors]
    by_cases rz : r=0
    · simp [rz]
    have hpr := dvd_pow_self (p:ℤ) rz
    exact ⟨fun h => (h0 (hpr.trans h)).elim,fun h =>
      (pr.not_isUnit (isUnit_iff_dvd_one.mpr (hpr.trans h))).elim⟩
  | succ i ih =>
    rw [Rates.factors]
    by_cases hl : (p:ℤ)∣R.rates.l (i+1)
    · have he := earlier R.rates h2 h3 (show i < i+1 by omega) hl
      have hx : ¬ (p:ℤ)∣R.P (i+1) 3 := by
        simpa only [pow_one] using (ih 1).not.mpr (by simpa using he)
      obtain ⟨ha,hb,ht,hr⟩ := R.data (i+1)
      have heq := fresh hn ha hb ht (hp (i+2)) hr (R.rates.good pr h2 h3 (i+1)) hx (r*2)
      rw [R.rates.nl,nextL,pow_mul,Int.pow_dvd_pow_iff (by decide : 2≠0),
        Int.pow_dvd_pow_iff (by decide : 2≠0)] at heq
      exact ⟨fun h => dvd_mul_of_dvd_right (heq.mpr h) _,fun h =>
        heq.mp ((pr.coprime_iff_not_dvd.mpr he).pow_left.dvd_of_dvd_mul_left h)⟩
    · have hd : ¬ (p:ℤ)∣D (R.rates.m i) (R.rates.l i) := by
        intro h
        apply hl
        rw [R.rates.nl,nextL]
        exact dvd_pow h (by decide : 2≠0)
      refine ((R.constant_of_unit hn hp (i+1) hl r).symm.trans (ih r)).trans ?_
      exact ⟨fun h => dvd_mul_of_dvd_left h _,fun h =>
        (pr.coprime_iff_not_dvd.mpr hd).pow_left.dvd_of_dvd_mul_right h⟩

#print axioms Chain.factors

end ThreeCubesResearch.ID.Radial

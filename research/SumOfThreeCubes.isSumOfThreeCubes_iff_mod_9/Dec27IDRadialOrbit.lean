import Dec27IDRadialStable

/-! A prime greater than three can appear in at most one denominator of the
normalized polar sequence, even before reducing the intermediate rates. -/
namespace ThreeCubesResearch.ID.Radial

def nextL (m l : ℤ) := D m l^2
def nextM (m l : ℤ) := nextL m l+gap m l

theorem fixed_factor (m l : ℤ) :
    4*nextM m l+5*nextL m l=9*l^3*(4*m+5*l) := by
  unfold nextM nextL D gap
  ring

variable {p : ℤ} {m l : ℤ}

def Good (p m l : ℤ) := ¬ (p∣m ∧ p∣l)
def Fixed (p m l : ℤ) := p∣l ∨ p∣4*m+5*l

theorem fixed_next (h : Fixed p m l) : Fixed p (nextM m l) (nextL m l) := by
  right
  rw [fixed_factor]
  rcases h with h | h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow h (by decide : 3≠0)) 9) _
  · exact dvd_mul_of_dvd_right h _

private theorem one_side (pr : Prime p) (h2 : ¬ p∣2)
    (hg : Good p m l) (hd : p∣D m l) : ¬ p∣l := by
  intro hl
  have hm : p∣2*m^2 := by
    rw [show 2*m^2=D m l-l*(2*m-l) by unfold D;ring]
    exact dvd_sub hd (dvd_mul_of_dvd_left hl _)
  exact hg ⟨pr.dvd_of_dvd_pow ((pr.dvd_mul.mp hm).resolve_left h2),hl⟩

theorem fixed_unit (pr : Prime p) (h2 : ¬ p∣2) (h3 : ¬ p∣3)
    (hg : Good p m l) (hf : Fixed p m l) : ¬ p∣nextL m l := by
  intro hd
  have hd' : p∣D m l := pr.dvd_of_dvd_pow hd
  have hl := one_side pr h2 hg hd'
  obtain h|h := hf
  · exact hl h
  have ht : p∣3*l^2 := by
    rw [show 3*l^2=(4*m+5*l)*(4*m-l)-8*D m l by unfold D;ring]
    exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right hd' _)
  exact hl (pr.dvd_of_dvd_pow ((pr.dvd_mul.mp ht).resolve_left h3))

theorem good_next (pr : Prime p) (h2 : ¬ p∣2) (h3 : ¬ p∣3)
    (hg : Good p m l) : Good p (nextM m l) (nextL m l) := by
  rintro ⟨hm,hl⟩
  have h : p∣9*l^3*(4*m+5*l) := by
    rw [←fixed_factor]
    exact dvd_add (dvd_mul_of_dvd_right hm 4) (dvd_mul_of_dvd_right hl 5)
  apply fixed_unit pr h2 h3 hg _ hl
  rcases pr.dvd_mul.mp h with h|h
  · rcases pr.dvd_mul.mp h with h|h
    · exact (h3 (pr.dvd_of_dvd_pow (by simpa using h : p∣(3:ℤ)^2))).elim
    · exact .inl (pr.dvd_of_dvd_pow h)
  · exact .inr h

structure Rates where
  m : ℕ → ℤ
  l : ℕ → ℤ
  initial : IsCoprime (m 0) (l 0)
  nm : ∀ i, m (i+1)=nextM (m i) (l i)
  nl : ∀ i, l (i+1)=nextL (m i) (l i)

theorem Rates.good (R : Rates) (pr : Prime p) (h2 : ¬ p∣2) (h3 : ¬ p∣3)
    (i : ℕ) : Good p (R.m i) (R.l i) := by
  induction i with
  | zero =>
    obtain ⟨a,b,h⟩ := R.initial
    rintro ⟨hm,hl⟩
    apply pr.not_isUnit
    apply isUnit_iff_dvd_one.mpr
    rw [←h]
    exact dvd_add (dvd_mul_of_dvd_right hm _) (dvd_mul_of_dvd_right hl _)
  | succ i ih =>
    rw [R.nm,R.nl]
    exact good_next pr h2 h3 ih

theorem Rates.later (R : Rates) (pr : Prime p) (h2 : ¬ p∣2) (h3 : ¬ p∣3)
    {i j : ℕ} (hi : p∣R.l i) (hij : i<j) : ¬ p∣R.l j := by
  obtain (_|j) := j
  · omega
  have hf : Fixed p (R.m j) (R.l j) := by
    have le : i≤j := by omega
    clear hij
    induction j,le using Nat.le_induction with
    | base => exact .inl hi
    | succ k _ ih =>
      rw [R.nm,R.nl]
      exact fixed_next ih
  rw [R.nl]
  exact fixed_unit pr h2 h3 (R.good pr h2 h3 j) hf

#print axioms fixed_factor
#print axioms Rates.good
#print axioms Rates.later

end ThreeCubesResearch.ID.Radial

import Dec28EBSide

namespace ThreeCubesResearch.BinaryContact

variable {p q m x y z n : ℤ}

theorem axis_or_pair (hm : Prime m) (s : ¬m∣6) (cp : IsCoprime p q)
    (d : m∣n) (nd : ¬m^4∣n) (hh : ¬m∣h6 p q)
    (e : (left4 p q x z)^4+n*(h6 p q)^2*right4 p q x z=0) :
    (m∣p ∧ m∣x) ∨ (m∣q ∧ m∣z) ∨ (m∣x ∧ m∣z) := by
  have dl := left_dvd hm e d
  by_cases dp : m∣p
  · exact Or.inl ⟨dp,first hm cp dp dl⟩
  by_cases dq : m∣q
  · exact Or.inr (Or.inl ⟨dq,last hm s cp dq dl⟩)
  have d3 : ¬m∣3 := fun h => s (dvd_trans h (by decide))
  have a := (((hm.coprime_iff_not_dvd.mpr d3).mul_right
    (hm.coprime_iff_not_dvd.mpr dp)).mul_right (hm.coprime_iff_not_dvd.mpr dq)).mul_right
      (hm.coprime_iff_not_dvd.mpr hh)
  have t := determinant dl (right_dvd hm e d nd hh)
  exact Or.inr (Or.inr ⟨a.dvd_of_dvd_mul_left t.1,a.dvd_of_dvd_mul_left t.2⟩)

theorem Chart.support (h : Chart n x z) (e : x^3+y^3+z^3=n)
    (hm : Prime m) (s : ¬m∣6) (d : m∣n) (nd : ¬m^4∣n) : m∣x*y*z := by
  obtain ⟨p,q,cp,v⟩ := h.inverse
  by_cases hh : m∣h6 p q
  · exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (third hm s cp hh e d (left_dvd hm v d)) _) _
  rcases axis_or_pair hm s cp d nd hh v with ⟨_,f⟩|⟨_,f⟩|⟨f,_⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left f _) _
  · exact dvd_mul_of_dvd_right f _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left f _) _

theorem Chart.label (h : Chart n x z) (e : x^3+y^3+z^3=n) :
    ∃ p q : ℤ, IsCoprime p q ∧ ∀ m : ℤ, Prime m → ¬m∣6 → m∣n → ¬m^3∣n →
      (m∣p ∧ m∣x) ∨ (m∣q ∧ m∣z) ∨ (m∣h6 p q ∧ m∣y) := by
  obtain ⟨p,q,cp,v⟩ := h.inverse
  refine ⟨p,q,cp,?_⟩
  intro m hm s d nd
  by_cases hh : m∣h6 p q
  · exact Or.inr (Or.inr ⟨hh,third hm s cp hh e d (left_dvd hm v d)⟩)
  have nd' : ¬m^4∣n := fun h => nd (dvd_trans (pow_dvd_pow m (by decide : 3≤4)) h)
  rcases axis_or_pair hm s cp d nd' hh v with t|t|⟨dx,dz⟩
  · exact Or.inl t
  · exact Or.inr (Or.inl t)
  have dy : m∣y := by
    apply hm.dvd_of_dvd_pow (n:=3)
    rw [show y^3=n-x^3-z^3 by linear_combination e]
    exact dvd_sub (dvd_sub d (dx.pow (by decide : (3:ℕ)≠0))) (dz.pow (by decide : (3:ℕ)≠0))
  exfalso
  apply nd
  rw [←e]
  exact dvd_add (dvd_add (pow_dvd_pow_of_dvd dx _) (pow_dvd_pow_of_dvd dy _))
    (pow_dvd_pow_of_dvd dz _)

#print axioms Chart.support
#print axioms Chart.label

end ThreeCubesResearch.BinaryContact

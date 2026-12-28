import Dec28EBInverse
import Mathlib.RingTheory.PrincipalIdealDomain

namespace ThreeCubesResearch.BinaryContact

variable {p q m n L R H : ℤ}

theorem primitive_pair (hm : Prime m) (cp : IsCoprime p q)
    (hp : m∣p) (hq : m∣q) : False := by
  obtain ⟨a,b,g⟩ := cp
  have u : m∣1 := g ▸ dvd_add (dvd_mul_of_dvd_right hp a) (dvd_mul_of_dvd_right hq b)
  exact hm.not_isUnit (isUnit_of_dvd_one u)

theorem left_dvd (hm : Prime m) (e : L^4+n*H^2*R=0) (d : m∣n) : m∣L := by
  apply hm.dvd_of_dvd_pow (n:=4)
  rw [show L^4= -(n*H^2*R) by linear_combination e]
  exact Int.dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _)

theorem right_dvd (hm : Prime m) (e : L^4+n*H^2*R=0)
    (d : m∣n) (u : ¬m^4∣n) (v : ¬m∣H) : m∣R := by
  by_contra h
  have c := (hm.coprime_iff_not_dvd.mpr v).pow_right (n:=2)
  have cp := (c.mul_right (hm.coprime_iff_not_dvd.mpr h)).pow_left (m:=4)
  apply u
  apply cp.dvd_of_dvd_mul_right
  rw [←mul_assoc,show n*H^2*R= -(L^4) by linear_combination e]
  exact Int.dvd_neg.mpr (pow_dvd_pow_of_dvd (left_dvd hm e d) _)

theorem axes (hm : Prime m) (s : ¬m∣6) (cp : IsCoprime p q) (d : m∣h6 p q) :
    ¬m∣p ∧ ¬m∣q ∧ ¬m∣q*(2*p^3-q^3) := by
  have a : ¬m∣p := by
    intro h
    apply primitive_pair hm cp h
    have e := dvd_sub d (dvd_mul_of_dvd_right (h.pow (by decide : (6:ℕ)≠0)) 8)
    unfold h6 at e
    rw [add_sub_cancel_left] at e
    exact hm.dvd_of_dvd_pow e
  have b : ¬m∣q := by
    intro h
    have e := dvd_sub d (h.pow (by decide : (6:ℕ)≠0))
    unfold h6 at e
    rw [add_sub_cancel_right] at e
    rcases hm.dvd_or_dvd e with u|u
    · exact s (hm.dvd_of_dvd_pow (n:=3) (dvd_trans u (by decide)))
    exact a (hm.dvd_of_dvd_pow u)
  refine ⟨a,b,?_⟩
  intro h
  have u := (hm.dvd_or_dvd h).resolve_left b
  have f : m∣12*p^6 := by
    rw [show 12*p^6=h6 p q+(2*p^3-q^3)*(2*p^3+q^3) by unfold h6;ring]
    exact dvd_add d (dvd_mul_of_dvd_left u _)
  rcases hm.dvd_or_dvd f with j|j
  · exact s (hm.dvd_of_dvd_pow (n:=2) (dvd_trans j (by decide)))
  exact a (hm.dvd_of_dvd_pow j)

#print axioms right_dvd
#print axioms axes

end ThreeCubesResearch.BinaryContact

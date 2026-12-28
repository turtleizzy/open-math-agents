import Dec28EBSupport
import Mathlib.FieldTheory.Finite.Basic

namespace ThreeCubesResearch.BinaryContact

variable {p q x y z n : ℤ} {m : ℕ}

theorem square_root (hm : m.Prime) (s : ¬(m:ℤ)∣6) (cp : IsCoprime p q)
    (h : (m:ℤ)∣h6 p q) : ∃ r : ZMod m, r^2 = -2 := by
  let _ : Fact m.Prime := ⟨hm⟩
  have pn : (p:ZMod m)≠0 := fun e => (axes (Nat.prime_iff_prime_int.mp hm) s cp h).1
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
  have tn : (2:ZMod m)≠0 := by
    intro u
    have t : ((2:ℤ):ZMod m)=0 := by exact_mod_cast u
    exact s (dvd_trans ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp t) (by decide))
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
  unfold h6 at e
  push_cast at e
  refine ⟨(q:ZMod m)^3/(2*(p:ZMod m)^3),?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero 2 (mul_ne_zero tn (pow_ne_zero 3 pn)))]
  linear_combination e

theorem Chart.nonresidue (h : Chart n x z) (hm : m.Prime)
    (s : ¬(m:ℤ)∣6) (d : (m:ℤ)∣n) (nd : ¬(m:ℤ)^4∣n)
    (u : ¬ ∃ r : ZMod m, r^2 = -2) : (m:ℤ)∣x*z := by
  obtain ⟨p,q,cp,v⟩ := h.inverse
  have hh : ¬(m:ℤ)∣h6 p q := fun f => u (square_root hm s cp f)
  rcases axis_or_pair (Nat.prime_iff_prime_int.mp hm) s cp d nd hh v with ⟨_,a⟩|⟨_,a⟩|⟨a,_⟩
  · exact dvd_mul_of_dvd_left a _
  · exact dvd_mul_of_dvd_right a _
  exact dvd_mul_of_dvd_left a _

#print axioms Chart.nonresidue

end ThreeCubesResearch.BinaryContact

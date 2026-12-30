import Dec30NXDGapStops

/-! Isolating the signed square from the prime exponents. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace DGap

variable {h : ℤ}

def Double (h : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ)∣h → (p:ℤ)^2∣h ∧ ¬(p:ℤ)^3∣h

theorem Double.divide {p : ℕ} {t : ℤ} (hp : p.Prime) (i : Double h)
    (e : h=(p:ℤ)^2*t) : Double t := by
  subst h
  intro q hq d
  have c : ¬ (q:ℤ)∣(p:ℤ) := by
    intro k
    have a := (Nat.prime_dvd_prime_iff_eq hq hp).mp (by exact_mod_cast k)
    subst q
    obtain ⟨r,rfl⟩ := d
    obtain ⟨_,u⟩ := i p hp (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    exact u ⟨r,by ring⟩
  obtain ⟨v,w⟩ := i q hq (dvd_mul_of_dvd_right d _)
  have cop := (Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr c
  exact ⟨cop.pow_left.pow_right.dvd_of_dvd_mul_left v, fun a => w (dvd_mul_of_dvd_right a _)⟩

theorem Double.shape {h : ℤ} (i : Double h) (w : h≠0) :
    ∃ r : ℤ, h=r^2 ∨ h= -r^2 := by
  by_cases u : h.natAbs=1
  · exact ⟨1,by norm_num;omega⟩
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd u
  obtain ⟨t,e⟩ := (i p hp (Int.natAbs_dvd_natAbs.mp (by simpa using d))).1
  have j : t≠0 := by rintro rfl; simp at e;exact w e
  have k : t.natAbs<h.natAbs := by
    rw [e,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt (by decide : 2≠0))
      (Int.natAbs_pos.mpr j)
  obtain ⟨r,d|d⟩ := Double.shape (i.divide hp e) j
  · exact ⟨p*r,.inl (by rw [e,d];ring)⟩
  exact ⟨p*r,.inr (by rw [e,d];ring)⟩
termination_by h.natAbs

#print axioms Double.shape

end DGap

end ThreeCubesResearch.NX

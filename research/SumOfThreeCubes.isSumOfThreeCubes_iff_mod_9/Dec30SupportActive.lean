import Dec30SupportTangent

/-! An active prime is a prime where the row differs from the center at some power. -/
namespace ThreeCubesResearch.Support

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder Axes
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

/-- Agreement at every power of a prime, in one coordinate. -/
def Agrees (D : ℤ) (A : Vec) (T : ℕ → Vec) (p : ℕ) (i : Fin 3) :=
  ∀ h : ℕ, (↑(p^h:ℕ):ℤ)∣A i-D*T (p^h) i

def Active (D : ℤ) (A : Vec) (T : ℕ → Vec) (p : ℕ) :=
  ∃ i, ¬Agrees D A T p i

variable {q h : ℕ} {i : Fin 3}

theorem agrees_above (f : Fixed n D A E T) (hp : p.Prime) (qp : 0< q) (d : p^h∣q)
    (s : Agrees D A T p i) : (↑(p^h:ℕ):ℤ)∣A i-D*T q i := by
  have pp := hp.pos
  have w := f.common (pow_pos pp h) (pow_pos pp h) qp (dvd_refl _) d i
  rw [show A i-D*T q i=A i-D*T (p^h) i+D*(T (p^h) i-T q i) by ring]
  exact dvd_add (s h) (dvd_mul_of_dvd_right w D)

theorem differs_above (f : Fixed n D A E T) (hp : p.Prime) (qp : 0< q) (d : p^h∣q)
    (s : ¬(↑(p^h:ℕ):ℤ)∣A i-D*T (p^h) i) : ¬(↑(p^h:ℕ):ℤ)∣A i-D*T q i := by
  intro a
  have pp := hp.pos
  have w := f.common (pow_pos pp h) qp (pow_pos pp h) d (dvd_refl _) i
  apply s
  rw [show A i-D*T (p^h) i=A i-D*T q i+D*(T q i-T (p^h) i) by ring]
  exact dvd_add a (dvd_mul_of_dvd_right w D)

theorem active_at_denominator (d : (p:ℤ)∣D) (z : ¬(p:ℤ)∣A i) :
    ¬Agrees D A T p i := by
  intro a
  have k := a 1
  rw [pow_one] at k
  exact z (by simpa using dvd_add k (dvd_mul_of_dvd_left d (T p i)))

theorem active_in_step (f : Fixed n D A E T) (hp : p.Prime) (s : Active D A T p) : p∣E := by
  by_contra r
  obtain ⟨i,k⟩ := s
  apply k
  intro h
  have a := pow_pos hp.pos h
  exact dvd_sub_comm.mp (Switch.away f a (dvd_refl _) a
    ((hp.coprime_iff_not_dvd.mpr r).symm.pow_right h) i)

#print axioms active_in_step

end ThreeCubesResearch.Support

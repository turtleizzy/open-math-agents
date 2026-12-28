import Dec28CompressPrimitive

/-! Three simultaneous divisibilities without any pairwise coprimality. -/
namespace ThreeCubesResearch.ThreeNorms

variable {a b c r m : ℤ}

def Apart (a b c : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ)∣a → (p:ℤ)∣b → (p:ℤ)∣c → False

theorem product_square (h : Apart a b c) (da : a∣r) (db : b∣r) (dc : c∣r) :
    a*b*c∣r^2 := by
  have cp : IsCoprime (Int.gcd a b:ℤ) c := by
    apply CRSplit.coprime_of_prime
    intro p hp d
    exact h p hp (dvd_trans d (Int.gcd_dvd_left ..)) (dvd_trans d (Int.gcd_dvd_right ..))
  obtain ⟨u,v,hu⟩ := cp
  rw [Int.gcd_eq_gcd_ab] at hu
  have e : r^2=a*(u*a.gcdA b)*(r*r)+b*(u*a.gcdB b)*(r*r)+c*v*(r*r) := by
    linear_combination -r^2*hu
  rw [e]
  apply dvd_add
  · apply dvd_add
    · rw [show a*b*c=a*(b*c) by ring,mul_assoc a (u*a.gcdA b)]
      exact mul_dvd_mul (dvd_refl a) (dvd_mul_of_dvd_right (mul_dvd_mul db dc) _)
    rw [show a*b*c=b*(a*c) by ring,mul_assoc b (u*a.gcdB b)]
    exact mul_dvd_mul (dvd_refl b) (dvd_mul_of_dvd_right (mul_dvd_mul da dc) _)
  rw [show a*b*c=c*(a*b) by ring,mul_assoc c v]
  exact mul_dvd_mul (dvd_refl c) (dvd_mul_of_dvd_right (mul_dvd_mul da db) _)

theorem expand_one (h : Apart a b c)
    (mb : IsCoprime m b) (mc : IsCoprime m c)
    (da : a∣r) (db : b∣r) (dc : c∣r) (dm : m∣r) :
    m*(a*b*c)∣r^2 := by
  obtain ⟨t,ht⟩ := da
  have e := product_square h ⟨t,ht⟩ db dc
  by_cases az : a=0
  · subst a
    simp [ht]
  have f : b*c∣r*t := by
    apply (mul_dvd_mul_iff_left az).mp
    rw [←mul_assoc,show a*(r*t)=r^2 by rw [ht];ring]
    exact e
  rw [show m*(a*b*c)=a*(m*(b*c)) by ring,show r^2=a*(r*t) by rw [ht];ring]
  exact mul_dvd_mul (dvd_refl a) ((mb.mul_right mc).mul_dvd (dvd_mul_of_dvd_left dm t) f)

#print axioms product_square
#print axioms expand_one

end ThreeCubesResearch.ThreeNorms

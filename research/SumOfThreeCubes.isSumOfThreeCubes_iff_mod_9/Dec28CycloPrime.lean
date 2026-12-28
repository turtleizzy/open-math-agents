import Dec28CycloChoices

/-! A prime power must choose one of the roots up to their difference. -/
namespace ThreeCubesResearch.CycloGap

variable {p a b m : ℤ} {k : ℕ}

theorem prime_square (hp : Prime p) (h : p^k∣m*a*b) :
    p^k∣m*a^2 ∨ p^k∣m*b^2 := by
  induction k generalizing a b m with
  | zero => simp
  | succ k ih =>
    by_cases db : p∣b
    · by_cases da : p∣a
      · obtain ⟨x,rfl⟩ := da
        obtain ⟨y,rfl⟩ := db
        rw [pow_succ',show m*(p*x)*(p*y)=p*(m*p*x*y) by ring] at h
        rw [pow_succ',show m*(p*x)^2=p*(m*p*x^2) by ring,show m*(p*y)^2=p*(m*p*y^2) by ring]
        exact (ih ((mul_dvd_mul_iff_left hp.ne_zero).mp h)).imp
          (mul_dvd_mul_left p) (mul_dvd_mul_left p)
      rw [show m*a*b=m*b*a by ring] at h
      right
      rw [sq,←mul_assoc]
      exact dvd_mul_of_dvd_left (hp.pow_dvd_of_dvd_mul_right _ da h) _
    left
    rw [sq,←mul_assoc]
    exact dvd_mul_of_dvd_left (hp.pow_dvd_of_dvd_mul_right _ db h) _

theorem prime_difference (hp : Prime p) (h : p^k∣m*a*b) :
    p^k∣m*(b-a)*a ∨ p^k∣m*(b-a)*b := by
  rcases prime_square hp h with t|t
  · left
    rw [show m*(b-a)*a=m*a*b-m*a^2 by ring]
    exact dvd_sub h t
  right
  rw [show m*(b-a)*b=m*b^2-m*a*b by ring]
  exact dvd_sub t h

#print axioms prime_difference

end ThreeCubesResearch.CycloGap

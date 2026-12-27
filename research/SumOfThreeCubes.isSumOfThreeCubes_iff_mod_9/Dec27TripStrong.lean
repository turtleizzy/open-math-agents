import Dec27TripGrowth

/-! A necessary inequality for any moving nontrivial input. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

variable {n A h g k S W Z : ℤ} {a s w : ℚ}

theorem Shift.growth (hA : A ≠ 0) (ht : h*Z-A≠0)
    (r : Shift n A h g k (A^2*(h*Z-A)) S W) :
    (n*h^3-A^3)^2 ≤ 12*n^5*|h*Z-A|^3 := by
  have q := r.height (by positivity)
  rw [abs_mul,abs_of_nonneg (sq_nonneg A)] at q
  refine le_of_mul_le_mul_left ?_ (show 0 < A^6 by positivity)
  linarith only [q]

theorem Contact.strong (r : Contact n a s w S W) (hn : a^3+(n:ℚ)≠0) :
    ∃ Z : ℤ, S*(S^2+3*W^2)+4*Z^3=4*n ∧
      (w.den:ℤ)^2 ∣ (a.num^3+n*(a.den:ℤ)^3)*S ∧
      w.num^2 ∣ 3*n*(a.num^2*(a.den*Z-a.num)) ∧
      (n*(a.den:ℤ)^3-a.num^3)^2 ≤ 12*n^5*|a.den*Z-a.num|^3 := by
  obtain ⟨z,hz,he⟩ := r.output
  have m := r.move (by exact_mod_cast a.den_pos) (by exact_mod_cast w.den_pos)
    a.isCoprime_num_den w.isCoprime_num_den (by simp) (by simp) hz
  refine ⟨z,he,m.divides.2,m.divides.1,m.growth ?_ ?_⟩
  · have hd := a.den_pos
    have ha := r.ne
    exact_mod_cast (show (a.num:ℚ)≠0 by rw [←Rat.mul_den_eq_num];positivity)
  intro bad
  have hd := a.den_pos
  have hu : (z:ℚ)=a := by
    apply mul_right_cancel₀ (show (a.den:ℚ)≠0 by positivity)
    rw [Rat.mul_den_eq_num,mul_comm]
    exact_mod_cast sub_eq_zero.mp bad
  have hf : (n:ℚ)-a^3≠0 := by
    intro bad
    have hs := r.pair
    have q := r.source
    rw [bad,mul_zero] at q
    exact (mul_ne_zero hs (by positivity : s^2+3*w^2≠0)) q.symm
  have d := Contact.delta hz
  rw [hu,sub_self,mul_zero,mul_zero] at d
  have hw := r.diff
  exact (by positivity : -4*((n:ℚ)-a^3)*(a^3+n)*w^2≠0) d.symm

#print axioms Contact.strong

end Return
end ThreeCubesResearch.NormPell.Trip

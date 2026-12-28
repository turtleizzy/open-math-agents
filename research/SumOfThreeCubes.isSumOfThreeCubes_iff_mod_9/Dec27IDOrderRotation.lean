import Dec27IDOrderMul

namespace ThreeCubesResearch.ID.Order

theorem rotation (x y L H : ℝ) (hx : 0<x) (hy : 1<y)
    (hl : 0<L) (hu : y*L<H) :
    ∃ k : ℕ, (L<x*y^k ∧ x*y^k<H) ∨ (L<x*(y⁻¹)^k ∧ x*(y⁻¹)^k<H) := by
  have hy' : 0<y := by linarith
  have hh : 0<H := lt_trans (by positivity) hu
  rcases le_or_gt x L with ht|ht
  · obtain ⟨k,h1,h2⟩ := exists_nat_pow_near ((one_le_div hx).mpr ht) hy
    refine ⟨k+1,Or.inl ⟨?_,?_⟩⟩
    · rw [mul_comm]
      exact (div_lt_iff₀ hx).mp h2
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hx).mp h1) hy'.le,hu]
  rcases lt_or_ge x H with he|he
  · exact ⟨0,Or.inl (by simpa using And.intro ht he)⟩
  obtain ⟨k,h1,h2⟩ := exists_nat_pow_near ((one_le_div hh).mpr he) hy
  refine ⟨k+1,Or.inr ?_⟩
  have hp : 0<y^(k+1) := by positivity
  rw [inv_pow,←div_eq_mul_inv]
  constructor
  · rw [lt_div_iff₀ hp,pow_succ]
    linarith only [mul_lt_mul_of_pos_left hu (show 0<y^k by positivity),
      (le_div_iff₀ hh).mp h1]
  rw [div_lt_iff₀ hp,mul_comm H]
  exact (div_lt_iff₀ hh).mp h2

theorem inverse (A B d e f : ℤ) (t : ℝ) (ht : t^3+A*t+B=0)
    (hu : norm A B d e f=1) :
    ∃ i j k : ℤ, norm A B i j k=1 ∧ evalAt t i j k=(evalAt t d e f)⁻¹ := by
  refine ⟨u A B d e f,v B d e f,w A d e f,?_,?_⟩
  · rw [adj_norm,hu,one_pow]
  apply eq_inv_of_mul_eq_one_right
  dsimp only [u,v,w]
  push_cast
  rw [← show u (A:ℝ) B d e f=(d-A*f:ℝ)^2+A*e^2+B*e*f by rfl]
  change evalAt t d e f*evalAt t (u (A:ℝ) B d e f) (v (B:ℝ) d e f) (w (A:ℝ) d e f)=1
  rw [real_product _ _ _ _ _ _ ht]
  unfold norm at *
  exact_mod_cast hu

#print axioms rotation
#print axioms inverse
end ThreeCubesResearch.ID.Order

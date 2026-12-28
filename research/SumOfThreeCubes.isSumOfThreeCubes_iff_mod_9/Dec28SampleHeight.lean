import Dec28SampleSize

/-! Every nonzero relation at a distant integer has height at least cubic in the integer. -/
namespace ThreeCubesResearch.SampleHeight

open Matrix Finset
variable {r h : W} {F : Forms} {q : T} {t N H : ℤ}

theorem Cut.upper (e : Cut r F t q h) (b : Bound r F N) (u : ∀ j, |q j|≤H)
    (l : 2*N≤|t|) (j : I) :
    |t| * |((sample r F).adjugate *ᵥ weighted r h) j|≤54*N^4*H := by
  let P := (sample r F).adjugate
  have k (i : I) (_ : i ∈ univ) :
      |t| * |P j i * weighted r h i|≤6*N^4*H := by
    rw [weighted,abs_mul,abs_mul,abs_pow]
    have pn := b.pos
    have c := mul_le_mul (b.inv j i)
      (pow_le_pow_left₀ (abs_nonneg _) (b.rad i) 2) (sq_nonneg _) pn.le
    have a := mul_le_mul c (e.small b u l i) (by positivity) (by positivity)
    dsimp [P]
    linarith only [a]
  change |t| * |∑ i, P j i * weighted r h i|≤_
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (abs_nonneg _)).trans ?_
  rw [mul_sum]
  exact (sum_le_sum k).trans (by simp [I];linarith)

theorem Cut.height (e : Cut r F t q h) (b : Bound r F N) (u : ∀ j, |q j|≤H)
    (l : 2*N≤|t|) (d : (sample r F).det≠0) (nq : q≠0) :
    |t|^3≤54*N^4*H := by
  obtain ⟨j,nj⟩ := e.detect d nq
  have a := e.upper b u l (2,j)
  rw [e.scale,abs_mul,abs_pow] at a
  have p : 1≤|((sample r F).adjugate *ᵥ h) (2,j)| := abs_pos.mpr nj
  have g := mul_le_mul_of_nonneg_left p (show 0≤|t|^3 by positivity)
  linarith only [g,a]

#print axioms Cut.height

end ThreeCubesResearch.SampleHeight

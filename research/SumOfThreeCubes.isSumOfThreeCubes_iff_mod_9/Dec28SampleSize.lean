import Dec28SampleScale
import Mathlib.Tactic.Positivity

/-! Uniform size bounds after division at nine distinct integers. -/
namespace ThreeCubesResearch.SampleHeight

open Matrix Finset
variable {r h : W} {F : Forms} {q : T} {t N H : ℤ}

structure Bound (r : W) (F : Forms) (N : ℤ) : Prop where
  pos : 0<N
  rad : ∀ i, |r i|≤N
  val : ∀ i j, |F i j|≤N
  inv : ∀ i j, |(sample r F).adjugate i j|≤N

theorem Bound.small (b : Bound r F N) (u : ∀ j, |q j|≤H) (i : I) :
    |(F *ᵥ q) i|≤3*N*H := by
  rw [mulVec,dotProduct]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have k : ∀ j ∈ (univ : Finset (Fin 3)), |F i j * q j|≤N*H := by
    intro j _
    rw [abs_mul]
    exact mul_le_mul (b.val i j) (u j) (abs_nonneg _) b.pos.le
  exact (sum_le_sum k).trans (by simp;linarith)

theorem Cut.small (e : Cut r F t q h) (b : Bound r F N) (u : ∀ j, |q j|≤H)
    (l : 2*N≤|t|) (i : I) :
    |t| * |h i|≤6*N*H := by
  have a := b.small u i
  rw [e i,abs_mul] at a
  have v : |t|≤2*|r i-t| := by
    have w : |t|≤|r i| +|r i-t| := by simpa using abs_sub (r i) (r i-t)
    linarith [b.rad i]
  exact (mul_le_mul_of_nonneg_right v (abs_nonneg _)).trans (by linarith)

#print axioms Cut.small

end ThreeCubesResearch.SampleHeight

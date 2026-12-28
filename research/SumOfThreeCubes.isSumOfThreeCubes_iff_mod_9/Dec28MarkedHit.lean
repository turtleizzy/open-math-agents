import Dec28MarkedRoots
import Dec27CREstimate

/-! The marked congruence, strict error bound and nonvanishing hold on the same row. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t Y d β : ℤ} {P M : ℕ} {U : Vec ℤ} {T : Eis}

def Marked (n L B : ℤ) (M : ℕ) :=
  ∃ Y d X Z : ℤ, Y^3-n=d*(X^2-X*Z+Z^2) ∧ B<d ∧ L*d<Y ∧
    L*|X+Z-d| <d ∧ X+Z≠d ∧ X+Z ≡ d [ZMOD M]

variable {l L : ℤ} {H : Eis}

theorem Seed.hit (s : Seed n P k C D U) (r : Range n P M)
    (h : BaseResidue n P β) (m : Mark n M l β H) (ek : l ≡ k [ZMOD 16*M])
    (rt : Rel M T H) (loc : Local n C D (4*M) T) (pl : 0<L)
    (w : Window L C D T) (B : ℤ) : Marked n L B M := by
  obtain ⟨a,b,pa,hpath⟩ := s.draw r h loc
  let t (i : ℕ) : ℤ := a*i+b
  let V (i : ℕ) := single n C D (t i) U
  choose Y g hrow using fun i => (hpath i).2
  have measured' : ∀ i : ℕ, Row n C D (A n C D*a*i+A n C D*b) (Y i) (g i) T (V i) U := by
    intro i
    rw [mul_assoc,←mul_add]
    exact hrow i
  have an := s.data.anonzero
  have ds := s.data.dpos
  have cs := s.data.cpos
  have pk : 0<Scale n C D T.norm := by
    unfold Scale
    exact mul_pos (mul_pos (sq_pos_of_ne_zero an) (by positivity)) loc.pos
  have pg : 0<Gain (A n C D*a) C := by
    have ap := s.chart.bounds.2.2
    unfold Gain
    positivity
  obtain ⟨i,hb,hy,he⟩ := ((measured measured').choose pk pg w B).exists
  have row := hrow i
  refine ⟨Y i,g i,(T*V i).re,(T*V i).im,?_,hb,hy,he,
    (row.single_no s.data s.chart pl w.fit (dvd_mul_right ..)).symm,
    m s ek (hpath i).1 rt row⟩
  rw [row.eq,norm_formula]

#print axioms Seed.hit

end ThreeCubesResearch.CubicBalance

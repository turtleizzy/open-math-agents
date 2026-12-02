import CubicGapExceptionalForwardHeight
import CubicGapOrbit

/-! Congruence-preserving unbounded returns of a selected exceptional conic
seed, with the complete prescribed matrix content and the fixed cubic gap. -/
namespace ThreeCubesResearch.CubicGapExceptionalPellReturns
open CubicGapExceptionalContraction CubicGapExceptionalHeight CubicGapOrbit

theorem unbounded {a b c d s t u v M : ℤ} (nf : Nonvanishing a b c d)
    (pos : 0<CubicGapDirections.hessian a b c d s t)
    (ns : ¬IsSquare (CubicGapDirections.hessian a b c d s t)) (nz : u≠0 ∨ v≠0)
    (hm : 0<M) (B : ℝ) :
    ∃ x y : ℤ, M∣x-u ∧ M∣y-v ∧ polar a b c d s t x y=polar a b c d s t u v ∧ B<(height x y:ℝ) := by
  obtain ⟨N,large⟩ := exists_nat_gt (max 0 B)
  let T := |a|+|b|+|c|+|d|
  obtain ⟨x,y,hx,hy,quad,grow⟩ := growing_polar (A:=3*a*s+b*t) (B:=b*s+c*t) (C:=c*s+3*d*t)
    nf (by rwa [CubicGapDirections.polar_discriminant]) (by rwa [CubicGapDirections.polar_discriminant])
    nz hm 0 0 (T*(N:ℤ)^3)
  refine ⟨x,y,hx,hy,quad,?_⟩
  have high : T*(N:ℤ)^3 < |cubic a b c d x y| := by simpa [cubic,PrimeDenominatorForms.form] using grow
  have past : (N:ℤ)<height x y := by
    by_contra! small
    have cov := cubic_le a b c d x y
    apply (not_lt_of_ge (cov.trans _)) high
    dsimp [T]
    gcongr; exact nonnegative ..
  exact (lt_of_le_of_lt (le_max_right 0 B) large).trans (by exact_mod_cast past)

theorem congr_matrix {a b c d k s t x y u v g : ℤ} (cx : g∣x-u) (cy : g∣y-v)
    (one : g∣linear₁ a b c d k s t u v) (two : g∣linear₂ a b c d k s t u v) :
    g∣linear₁ a b c d k s t x y ∧ g∣linear₂ a b c d k s t x y := by
  obtain ⟨i,hi⟩ := cx
  obtain ⟨j,hj⟩ := cy
  have ex : x=u+g*i := by linarith
  have ey : y=v+g*j := by linarith
  constructor
  · apply (dvd_iff_dvd_of_dvd_sub (a:=g) (b:=linear₁ a b c d k s t x y)
      (c:=linear₁ a b c d k s t u v) _).mpr one
    refine ⟨linear₁ a b c d k s t i j,?_⟩; rw [ex,ey]; dsimp [linear₁]; ring
  · apply (dvd_iff_dvd_of_dvd_sub (a:=g) (b:=linear₂ a b c d k s t x y)
      (c:=linear₂ a b c d k s t u v) _).mpr two
    refine ⟨linear₂ a b c d k s t i j,?_⟩; rw [ex,ey]; dsimp [linear₂]; ring

theorem gap_fixed (a b c d k s t x y r : ℤ)
    (eqn : k*polar a b c d s t x y=r^2*level a b c d k s t) :
    k*(cubic a b c d (x+r*s) (y+r*t)-cubic a b c d (x-r*s) (y-r*t)) =
      2*r^3*(level a b c d k s t+k*cubic a b c d s t) := by
  dsimp [cubic,level,polar] at eqn ⊢; linear_combination 2*r*eqn

#print axioms unbounded
#print axioms congr_matrix
#print axioms gap_fixed
end ThreeCubesResearch.CubicGapExceptionalPellReturns

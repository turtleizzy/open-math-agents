import MidpointPrimeDirections
import Mathlib.NumberTheory.FLT.Three

/-! No rational points at infinity on the fixed-level midpoint cover for a
prime direction of sufficiently large first-power cofactor. -/
namespace ThreeCubesResearch.MidpointRationalBoundary
open MidpointPrimeDirections

theorem flex {x y z : ℤ} (eq : cubes x y z=0) :
    (x=0 ∧ y+z=0) ∨ (y=0 ∧ x+z=0) ∨ (z=0 ∧ x+y=0) := by
  unfold cubes at eq
  have negsum {u v : ℤ} (h : u^3+v^3=0) : u+v=0 := by
    have t : u = -v := (show Odd 3 by decide).pow_injective (by linear_combination h)
    omega
  by_cases hx : x=0
  · exact Or.inl ⟨hx,negsum (by simpa [hx] using eq)⟩
  by_cases hy : y=0
  · exact Or.inr (Or.inl ⟨hy,negsum (by simpa [hy] using eq)⟩)
  by_cases hz : z=0
  · exact Or.inr (Or.inr ⟨hz,negsum (by simpa [hz] using eq)⟩)
  exact ((fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) x y (-z) hx hy
    (neg_ne_zero.mpr hz) (by linear_combination eq)).elim

private theorem sum_zero {x y z : ℤ} (h : cubes x y z=0) : x+y+z=0 := by
  rcases flex h with h|h|h <;> omega

def exceptional (a b c : ℤ) := a+b+c=0 ∨ a+b=0 ∨ a+c=0 ∨ b+c=0

theorem boundary {a b c x y z h : ℤ}
    (nonzero : x≠0 ∨ y≠0 ∨ z≠0 ∨ h≠0) (f : cubes x y z=0)
    (q : 3*(a*x^2+b*y^2+c*z^2)+3*h*(a^2*x+b^2*y+c^2*z)+h^2*cubes a b c=0) :
    exceptional a b c := by
  by_cases hh : h=0
  · subst h
    have tangent : a*x^2+b*y^2+c*z^2=0 := by simpa using q
    have pair {u v A B : ℤ} (sum : u+v=0) (nz : u≠0 ∨ v≠0) (t : A*u^2+B*v^2=0) :
        A+B=0 := by
      have hv : v= -u := by omega
      have hu : u≠0 := by omega
      exact (mul_eq_zero.mp (show (A+B)*u^2=0 by rw [hv] at t;linear_combination t)).resolve_right (pow_ne_zero _ hu)
    rcases flex f with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩
    · exact Or.inr (Or.inr (Or.inr (pair s (by tauto) (by simpa [r] using tangent))))
    · exact Or.inr (Or.inr (Or.inl (pair s (by tauto) (by simpa [r] using tangent))))
    · exact Or.inr (Or.inl (pair s (by tauto) (by simpa [r] using tangent)))
  · have other : cubes (x+h*a) (y+h*b) (z+h*c)=0 := by
      dsimp [cubes] at *
      linear_combination f+h*q
    exact Or.inl ((mul_eq_zero.mp (show h*(a+b+c)=0 by linear_combination sum_zero other-sum_zero f)).resolve_left hh)

private theorem not_cube {D p k : ℤ} (pr : Prime p) (good : ¬p∣D) (eq : k^3=D*p) : False := by
  have dv : p∣k^3 := eq ▸ dvd_mul_left p D
  obtain ⟨t,eqt⟩ := pr.dvd_of_dvd_pow dv
  apply good
  refine ⟨p*t^3,?_⟩
  apply mul_left_cancel₀ pr.ne_zero
  rw [eqt] at eq
  linear_combination -eq

private theorem large_sum {D p a b c : ℤ} (pos : 0<D) (large : 2*D<p)
    (prod : 3*a*b*c=D*p) (sum : a+b+c=0) (dv : p∣a) : False := by
  have hp : 0<p := by omega
  have an : a≠0 := fun e => (mul_ne_zero pos.ne' hp.ne') (by simpa [e] using prod.symm)
  obtain ⟨k,e⟩ := dv
  have f : D=3*k*b*c := by
    apply mul_left_cancel₀ hp.ne'
    rw [e] at prod
    linear_combination -prod
  have bd : b∣D := ⟨3*k*c,by rw [f];ring⟩
  have cd : c∣D := ⟨3*k*b,by rw [f];ring⟩
  have b₁ := Int.le_of_dvd pos bd
  have b₂ := Int.le_of_dvd pos (neg_dvd.mpr bd)
  have c₁ := Int.le_of_dvd pos cd
  have c₂ := Int.le_of_dvd pos (neg_dvd.mpr cd)
  have ad : p∣a := ⟨k,e⟩
  rcases lt_or_gt_of_ne an with sa|sa
  · have := Int.le_of_dvd (neg_pos.mpr sa) (dvd_neg.mpr ad)
    omega
  · have := Int.le_of_dvd sa ad
    omega

theorem excluded {D p a b c : ℤ} (pos : 0<D) (large : 2*D<p) (three : 3<p)
    (pr : Prime p) (good : ¬p∣D) (f : cubes a b c=D*p) : ¬exceptional a b c := by
  dsimp [cubes] at f
  rintro (sum|sum|sum|sum)
  · have prod : 3*a*b*c=D*p := by
      linear_combination f-(a^2+b^2+c^2-a*b-a*c-b*c)*sum
    have dv : p∣3*a*b*c := prod ▸ dvd_mul_left _ _
    have small : ¬p∣3 := fun dd => (not_le.mpr three) (Int.le_of_dvd (by decide) dd)
    rcases pr.dvd_mul.mp dv with dab|dc
    · rcases pr.dvd_mul.mp dab with da|db
      · exact large_sum pos large prod sum ((pr.dvd_mul.mp da).resolve_left small)
      · exact large_sum pos large (a:=b) (b:=a) (c:=c) (by linear_combination prod) (by omega) db
    · exact large_sum pos large (a:=c) (b:=a) (c:=b) (by linear_combination prod) (by omega) dc
  · exact not_cube pr good (k:=c) (by linear_combination f-(a^2-a*b+b^2)*sum)
  · exact not_cube pr good (k:=b) (by linear_combination f-(a^2-a*c+c^2)*sum)
  · exact not_cube pr good (k:=a) (by linear_combination f-(b^2-b*c+c^2)*sum)

theorem no_boundary {D p a b c x y z h : ℤ} (pos : 0<D) (large : 2*D<p) (three : 3<p)
    (pr : Prime p) (good : ¬p∣D) (level : cubes a b c=D*p)
    (f : cubes x y z=0)
    (q : 3*(a*x^2+b*y^2+c*z^2)+3*h*(a^2*x+b^2*y+c^2*z)+h^2*cubes a b c=0) :
    x=0 ∧ y=0 ∧ z=0 ∧ h=0 := by
  by_contra! nz
  exact excluded pos large three pr good level (boundary (by tauto) f q)

#print axioms boundary
#print axioms no_boundary
end ThreeCubesResearch.MidpointRationalBoundary

import CubicGapDirections
import Mathlib.NumberTheory.Pell
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! Pell automorphisms preserving the difference of two cubic values. -/
namespace ThreeCubesResearch.CubicGapPell

open CubicGapDirections PrimeDenominatorForms

theorem nonsquare_mul_square {D m : ℤ} (ns : ¬IsSquare D) (hm : m≠0) :
    ¬IsSquare (D*m^2) := by
  rintro ⟨z,hz⟩
  have div : m^2∣z^2 := ⟨D,by linear_combination -hz⟩
  obtain ⟨k,hk⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp div
  apply ns
  refine ⟨k,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hm)
  rw [hk] at hz
  linear_combination hz

/-- A large positive Pell automorphism which acts as the identity modulo `M`.
Applying Pell's theorem at `D*(M*k)^2` and squaring the unit simultaneously
gives the desired size and fixes both residues. -/
theorem large_solution {D M : ℤ} (hD : 0<D) (ns : ¬IsSquare D) (hM : 0<M) (H : ℤ) :
    ∃ x y : ℤ, x^2-D*y^2=1 ∧ H<y ∧ 0<y ∧ y<x ∧ M∣x-1 ∧ M∣y := by
  let k := |H|+1
  let m := M*k
  have hk : 0<k := by dsimp [k]; positivity
  have hm : 0 < m := mul_pos hM hk
  have dn : 0<D*m^2 := mul_pos hD (sq_pos_of_ne_zero hm.ne')
  obtain ⟨p,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare dn (nonsquare_mul_square ns hm.ne')
  have norm := p.prop
  let u := p.x
  let v := m*p.y
  have hu : 1<u := hx
  have hv : 0<v := mul_pos hm hy
  have hnorm : u^2-D*v^2=1 := by dsimp [u,v]; linear_combination norm
  let x := 2*u^2-1
  let y := 2*u*v
  have eqn : x^2-D*y^2=1 := by dsimp [x,y]; linear_combination 4*u^2*hnorm
  have lm : k ≤ m := by dsimp [m]; nlinarith [mul_le_mul_of_nonneg_right (show 1≤M by omega) hk.le]
  have lv : m≤v := by dsimp [v]; nlinarith [mul_le_mul_of_nonneg_left (show 1≤p.y by omega) hm.le]
  have vy : v≤y := by dsimp [y]; nlinarith [mul_le_mul_of_nonneg_right (show 1≤u by omega) hv.le]
  have yy : 0<y := lt_of_lt_of_le hv vy
  have xx : 0<x := by dsimp [x]; nlinarith [sq_nonneg (u-1)]
  have xy : y<x := by
    by_contra! h
    have hh := pow_le_pow_left₀ xx.le h 2
    nlinarith [mul_le_mul_of_nonneg_right (show 1≤D by omega) (sq_nonneg y)]
  refine ⟨x,y,eqn,?_,yy,xy,?_,?_⟩
  · dsimp [k] at lm; linarith [le_abs_self H]
  · refine ⟨2*D*M*k^2*p.y^2,?_⟩
    dsimp [x,u,m] at norm ⊢
    linear_combination 2*norm
  · exact ⟨2*u*k*p.y,by dsimp [y,v,m]; ring⟩

def nextX (B C u v x y : ℤ) : ℤ := x*u+y*(-B*u-C*v)
def nextY (A B u v x y : ℤ) : ℤ := x*v+y*(A*u+B*v)

theorem preserves_quadratic {A B C u v x y : ℤ} (norm : x^2-(B^2-A*C)*y^2=1) :
    quadratic A (2*B) C (nextX B C u v x y) (nextY A B u v x y)=quadratic A (2*B) C u v := by
  unfold quadratic nextX nextY
  linear_combination (A*u^2+2*B*u*v+C*v^2)*norm

theorem preserves_residues {A B C u v x y M : ℤ} (hx : M∣x-1) (hy : M∣y) :
    M∣nextX B C u v x y-u ∧ M∣nextY A B u v x y-v := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨⟨a*u+b*(-B*u-C*v),by unfold nextX; linear_combination u*ha+(-B*u-C*v)*hb⟩,
    ⟨a*v+b*(A*u+B*v),by unfold nextY; linear_combination v*ha+(A*u+B*v)*hb⟩⟩

theorem anisotropic {A B C u v : ℤ} (ns : ¬IsSquare (B^2-A*C)) (nonzero : u≠0 ∨ v≠0) :
    quadratic A (2*B) C u v≠0 := by
  intro hz
  by_cases hv : v=0
  · have hu : u≠0 := nonzero.resolve_right (not_not.mpr hv)
    have ha : A=0 := by simpa [quadratic,hv,hu] using hz
    exact ns ⟨B,by rw [ha]; ring⟩
  · apply nonsquare_mul_square ns hv
    refine ⟨A*u+B*v,?_⟩
    dsimp [quadratic] at hz
    linear_combination -A*hz

#print axioms large_solution
#print axioms preserves_quadratic
#print axioms anisotropic
end ThreeCubesResearch.CubicGapPell

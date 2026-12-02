import CubicGapPell
import SquarefreeCubicParameters

/-! On a nonsplit indefinite polar conic, both cubic values in a symmetric
pair become arbitrarily large while their difference stays fixed. -/
namespace ThreeCubesResearch.CubicGapOrbit

open CubicGapDirections CubicGapPell PrimeDenominatorForms

def Nonvanishing (a b c d : ℤ) : Prop :=
  ∀ x y : ℤ, (x≠0 ∨ y≠0) → form a b c d x y≠0

theorem of_irreducible {a b c d : ℤ} (ha : a≠0) (hi : Irreducible (polynomial a b c d)) :
    Nonvanishing a b c d := by
  intro x y h
  by_cases hy : y=0
  · have hx := h.resolve_right (not_not.mpr hy)
    simp [form,hy,ha,hx]
  · exact SquarefreeCubicParameters.integer_value_ne_zero ha hi x y hy

theorem substitution (a b c d u v i j x y : ℤ) :
    form a b c d (x*u+y*i) (x*v+y*j) = form (form a b c d u v)
      (polar a b c d i j u v) (polar a b c d u v i j) (form a b c d i j) x y := by
  unfold form polar quadratic
  ring

private theorem leading {a b c d u v i j : ℤ} (nf : Nonvanishing a b c d)
    (det : u*j-v*i≠0) (D : ℤ) :
    form a b c d u v*D+polar a b c d u v i j≠0 ∨
      polar a b c d i j u v*D+form a b c d i j≠0 := by
  let A := form a b c d u v
  let B := polar a b c d i j u v
  let C := polar a b c d u v i j
  let E := form a b c d i j
  have hA : A≠0 := nf u v (by by_contra! h; obtain ⟨rfl,rfl⟩ := h; simp at det)
  change A*D+C≠0 ∨ B*D+E≠0
  by_contra! both
  obtain ⟨h1,h2⟩ := both
  have nonzero : (-B*u+A*i)≠0 ∨ (-B*v+A*j)≠0 := by
    by_contra! h
    have bad : A*(u*j-v*i)=0 := by linear_combination u*h.2-v*h.1
    exact (mul_ne_zero hA det) bad
  apply nf _ _ nonzero
  rw [substitution]
  change form A B C E (-B) A=0
  unfold form
  linear_combination A^3*h2-B*A^2*h1

private theorem quadratic_term {r s y : ℤ} (nonzero : r≠0) (hy : |s|+1<y) : r*y^2+s≠0 := by
  intro hz
  have he : |r| * y^2= |s| := by
    have h := congrArg abs (show r*y^2= -s by linarith)
    simpa [abs_mul,abs_of_nonneg (sq_nonneg y)] using h
  have hr : 1≤|r| := by have := abs_pos.mpr nonzero; omega
  have y1 : 0≤y-1 := by linarith [abs_nonneg s]
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg y),mul_nonneg y1 (by omega : 0≤y)]

private theorem choose_sign {P Q H : ℤ} (large : H < |P| ∨ H < |Q|) :
    H < |P+Q| ∨ H < |P-Q| := by
  by_contra! small
  obtain ⟨l₁,h₁⟩ := abs_le.mp small.1
  obtain ⟨l₂,h₂⟩ := abs_le.mp small.2
  rcases large with hp | hq
  · have := abs_le.mpr (show -H≤P ∧ P≤H by constructor <;> linarith)
    omega
  · have := abs_le.mpr (show -H≤Q ∧ Q≤H by constructor <;> linarith)
    omega

/-- On a Pell conic, the odd cubic plus any linear form has unbounded absolute
value in every residue progression returning to its initial vector. -/
theorem growing_polar {a b c d A B C u v M : ℤ} (nf : Nonvanishing a b c d)
    (hd : 0<B^2-A*C) (ns : ¬IsSquare (B^2-A*C)) (nz : u≠0 ∨ v≠0)
    (hM : 0<M) (l m H : ℤ) :
    ∃ x y : ℤ, M∣x-u ∧ M∣y-v ∧ quadratic A (2*B) C x y=quadratic A (2*B) C u v ∧
      H < |form a b c d x y+l*x+m*y| := by
  let D := B^2-A*C
  let i := -B*u-C*v
  let j := A*u+B*v
  have det : u*j-v*i≠0 := by
    have he : u*j-v*i=quadratic A (2*B) C u v := by dsimp [i,j,quadratic]; ring
    rw [he]; exact anisotropic ns nz
  let a₀ := form a b c d u v
  let a₁ := polar a b c d i j u v
  let a₂ := polar a b c d u v i j
  let a₃ := form a b c d i j
  let P := a₀*D+a₂
  let Q := a₁*D+a₃
  let R := a₀+l*u+m*v
  let S := a₁+l*i+m*j
  have high : P≠0 ∨ Q≠0 := leading nf det D
  obtain ⟨X,Y,norm,big,pos,ltX,mX,mY⟩ := large_solution hd ns hM (|H|+|R|+|S|+2)
  have hyH : H<Y := by linarith [le_abs_self H,abs_nonneg R,abs_nonneg S]
  have hxpos := pos.trans ltX
  have rlarge : H < |X*(P*Y^2+R)| ∨ H < |Y*(Q*Y^2+S)| := by
    rcases high with hp | hq
    · have hn := quadratic_term hp (by linarith [abs_nonneg H,abs_nonneg S] : |R|+1<Y)
      have hh : 1≤|P*Y^2+R| := by have := abs_pos.mpr hn; omega
      left; rw [abs_mul,abs_of_pos hxpos]
      nlinarith [mul_le_mul_of_nonneg_left hh hxpos.le]
    · have hn := quadratic_term hq (by linarith [abs_nonneg H,abs_nonneg R] : |S|+1<Y)
      have hh : 1≤|Q*Y^2+S| := by have := abs_pos.mpr hn; omega
      right; rw [abs_mul,abs_of_pos pos]
      nlinarith [mul_le_mul_of_nonneg_left hh pos.le]
  have finish (z : ℤ) (eqn : X^2-D*z^2=1) (mz : M∣z)
      (grow : H < |X*(P*z^2+R)+z*(Q*z^2+S)|) :
      ∃ x y : ℤ, M∣x-u ∧ M∣y-v ∧ quadratic A (2*B) C x y=quadratic A (2*B) C u v ∧
        H < |form a b c d x y+l*x+m*y| := by
    let x := nextX B C u v X z
    let y := nextY A B u v X z
    obtain ⟨mx,my⟩ := preserves_residues (A:=A) (B:=B) (C:=C) (u:=u) (v:=v) mX mz
    refine ⟨x,y,mx,my,preserves_quadratic eqn,?_⟩
    have eq : form a b c d x y+l*x+m*y=X*(P*z^2+R)+z*(Q*z^2+S) := by
      change form a b c d (X*u+z*i) (X*v+z*j)+l*(X*u+z*i)+m*(X*v+z*j)=_
      rw [substitution]
      change form a₀ a₁ a₂ a₃ X z+_+_=_
      dsimp only [P,Q,R,S,form]
      linear_combination (a₀*X+a₁*z)*eqn
    simpa only [eq] using grow
  rcases choose_sign rlarge with plus | minus
  · exact finish Y norm mY plus
  · apply finish (-Y) (by simpa [even_two.neg_pow] using norm) (dvd_neg.mpr mY)
    simpa only [neg_sq,neg_mul,←sub_eq_add_neg] using minus

#print axioms growing_polar
end ThreeCubesResearch.CubicGapOrbit

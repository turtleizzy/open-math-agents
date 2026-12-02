import GoodPrimeProgressions

/-! Symmetric shifts of a binary cubic and directions whose quadratic polar
admits nontrivial Pell automorphisms. -/
namespace ThreeCubesResearch.CubicGapDirections

open PrimeDenominatorForms

def quadratic (A B C x y : ℤ) : ℤ := A*x^2+B*x*y+C*y^2

/-- The directional derivative at `(x,y)` of the cubic in direction `(s,t)`. -/
def polar (a b c d s t x y : ℤ) : ℤ :=
  quadratic (3*a*s+b*t) (2*(b*s+c*t)) (c*s+3*d*t) x y

/-- One quarter of the discriminant of the directional derivative. -/
def hessian (a b c d s t : ℤ) : ℤ :=
  quadratic (b^2-3*a*c) (b*c-9*a*d) (c^2-3*b*d) s t

theorem polar_discriminant (a b c d s t : ℤ) :
    (b*s+c*t)^2-(3*a*s+b*t)*(c*s+3*d*t)=hessian a b c d s t := by
  unfold hessian quadratic
  ring

theorem symmetric_difference (a b c d s t x y : ℤ) :
    form a b c d (x+s) (y+t)-form a b c d (x-s) (y-t) =
      2*(polar a b c d s t x y+form a b c d s t) := by
  unfold form polar quadratic
  ring

/-- On a line orthogonal to the cubic gradient, arbitrarily many symmetric
shifts have pairwise differences independent of the running parameter `k`. -/
theorem ray_values {a b c d u v s t : ℤ} (tangent : polar a b c d s t u v=0)
    (k j : ℤ) :
    form a b c d (k*u+j*s) (k*v+j*t) =
      k^3*form a b c d u v + k*j^2*polar a b c d u v s t + j^3*form a b c d s t := by
  unfold polar quadratic form at *
  linear_combination k^2*j*tangent

theorem rotated_gradient (a b c d x y : ℤ) :
    hessian a b c d (b*x^2+2*c*x*y+3*d*y^2) (-(3*a*x^2+2*b*x*y+c*y^2)) =
      hessian a b c d x y ^ 2 := by
  unfold hessian quadratic
  ring

private theorem square_gap {x w k : ℤ} (hw : 0≤w) (hn : k≠0) (e : x^2=w^2+k) :
    w≤|k| := by
  have hk : k=(|x|-w)*(|x|+w) := by nlinarith [sq_abs x]
  have nz : |x|-w≠0 := by
    intro h
    apply hn
    rw [hk,h,zero_mul]
  have hb : 1≤abs (|x|-w) := by have := abs_pos.mpr nz; omega
  rw [hk,abs_mul,abs_of_nonneg (add_nonneg (abs_nonneg x) hw)]
  have h := mul_le_mul_of_nonneg_right hb (add_nonneg (abs_nonneg x) hw)
  linarith [abs_nonneg x]

/-- Starting along a ray with a nonzero square quadratic value, perturb it by
any independent vector. Past a finite threshold the new value is positive and
nonsquare. The proof uses the gap between consecutive integer squares. -/
theorem nonsquare_perturbation {A B C u v x y h : ℤ} (hh : h≠0)
    (value : quadratic A B C u v=h^2) (disc : 4*A*C-B^2≠0) (ind : u*y-v*x≠0) :
    ∃ N : ℤ, ∀ k : ℤ, N≤k →
      0<quadratic A B C (k*u+x) (k*v+y) ∧ ¬IsSquare (quadratic A B C (k*u+x) (k*v+y)) := by
  let L := 2*A*u*x+B*(u*y+v*x)+2*C*v*y
  let K := (4*A*C-B^2)*(u*y-v*x)^2
  have nk : K≠0 := mul_ne_zero disc (pow_ne_zero 2 ind)
  refine ⟨|L|+|K|+2,?_⟩
  intro k big
  let w := 2*h^2*k+L
  have hpos : 1≤h^2 := by have := sq_pos_of_ne_zero hh; omega
  have kpos : 0≤k := by linarith [abs_nonneg L,abs_nonneg K]
  have large : |K|+1≤w := by
    dsimp [w]
    linarith [mul_le_mul_of_nonneg_right hpos kpos,neg_le_abs L]
  have wpos : 0≤w := by linarith [abs_nonneg K]
  have eqn : 4*h^2*quadratic A B C (k*u+x) (k*v+y)=w^2+K := by
    rw [show w=2*(quadratic A B C u v)*k+L by rw [value],←value]
    dsimp [L,K,quadratic]
    ring
  constructor
  · by_contra! bad
    have nonpos := mul_nonpos_of_nonneg_of_nonpos (show 0≤4*h^2 by positivity) bad
    have wone : 0≤w-1 := by linarith [abs_nonneg K]
    nlinarith [mul_nonneg wpos wone,neg_le_abs K]
  · rintro ⟨z,hz⟩
    have esq : (2*h*z)^2=w^2+K := by rw [hz] at eqn; nlinarith only [eqn]
    have := square_gap wpos nk esq
    omega

/-- Every nonsingular binary cubic has an integral direction where the polar
discriminant is positive and nonsquare. -/
theorem exists_pell_direction {a b c d : ℤ}
    (hd : BinaryCubicValues.discriminant a b c d≠0) :
    ∃ s t : ℤ, 0<hessian a b c d s t ∧ ¬IsSquare (hessian a b c d s t) := by
  let A := b^2-3*a*c
  let B := b*c-9*a*d
  let C := c^2-3*b*d
  have discr : 4*A*C-B^2≠0 := by
    have he : 4*A*C-B^2=3*BinaryCubicValues.discriminant a b c d := by
      dsimp [A,B,C,BinaryCubicValues.discriminant]
      ring
    rw [he]
    exact mul_ne_zero (by decide) hd
  have some_value : ∃ x y : ℤ, hessian a b c d x y≠0 := by
    by_contra! no
    have ha := no 1 0
    have hc := no 0 1
    have hb := no 1 1
    change quadratic A B C 1 0=0 at ha
    change quadratic A B C 0 1=0 at hc
    change quadratic A B C 1 1=0 at hb
    simp [quadratic] at ha hc hb
    simp [ha,hc] at hb
    exact discr (by simp [ha,hb,hc])
  obtain ⟨x,y,nonzero⟩ := some_value
  let u := b*x^2+2*c*x*y+3*d*y^2
  let v := -(3*a*x^2+2*b*x*y+c*y^2)
  have val : quadratic A B C u v=hessian a b c d x y^2 := rotated_gradient ..
  have ind : ∃ m n : ℤ, u*n-v*m≠0 := by
    by_cases hu : u=0
    · have hv : v≠0 := by
        intro hz
        rw [hu,hz] at val
        simp [quadratic] at val
        exact (pow_ne_zero 2 nonzero) val.symm
      exact ⟨1,0,by simpa using hv⟩
    · exact ⟨0,1,by simpa using hu⟩
  obtain ⟨m,n,hind⟩ := ind
  obtain ⟨N,next⟩ := nonsquare_perturbation nonzero val discr hind
  exact ⟨N*u+m,N*v+n,next N le_rfl⟩

#print axioms symmetric_difference
#print axioms ray_values
#print axioms exists_pell_direction
end ThreeCubesResearch.CubicGapDirections

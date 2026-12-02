import InertPrimeCancellation

/-! Exact identities supporting the two analytic upper bounds on
prime-denominator failures with a small coordinate. -/
namespace ThreeCubesResearch.FailureCoordinateFibers

theorem fermat_to_mordell (u v m : ℚ) (h : u^3+v^3=m) (nz : m≠0) :
    u+v≠0 ∧ (36*m*(u-v)/(u+v))^2 = (12*m/(u+v))^3-432*m^2 := by
  have den : u+v≠0 := by
    intro same
    apply nz
    rw [←h,show u = -v by linarith];ring
  refine ⟨den,?_⟩
  field_simp [den]
  rw [←h];ring

theorem fermat_fiber_injective (m : ℚ) (nz : m≠0) (u v a b : ℚ)
    (h : u^3+v^3=m) (h' : a^3+b^3=m)
    (x : 12*m/(u+v)=12*m/(a+b))
    (y : 36*m*(u-v)/(u+v)=36*m*(a-b)/(a+b)) : u=a ∧ v=b := by
  have s := (fermat_to_mordell u v m h nz).1
  have t := (fermat_to_mordell a b m h' nz).1
  have xx := (div_eq_div_iff s t).mp x
  have same : u+v=a+b := by
    exact mul_left_cancel₀ (by positivity : (12:ℚ)*m≠0) xx.symm
  rw [same] at y
  have yy : (36*m)*(u-v)=(36*m)*(a-b) := (div_left_inj' t).mp y
  have diff := mul_left_cancel₀ (by positivity : (36:ℚ)*m≠0) yy
  constructor <;> linarith

theorem pair_cubic (x y : ℤ) : |x+y|^3≤4*|x^3+y^3| := by
  have eq : x^3+y^3=(x+y)*(x^2-x*y+y^2) := by ring
  have pos : 0≤x^2-x*y+y^2 := by nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
  have cmp : (x+y)^2≤4*(x^2-x*y+y^2) := by nlinarith [sq_nonneg (x-y)]
  rw [eq,abs_mul,abs_of_nonneg pos,pow_succ, sq_abs]
  linarith only [mul_le_mul_of_nonneg_right cmp (abs_nonneg (x+y))]

theorem pair_cusp (x y : ℤ) :
    3*|x+y| * ((max x.natAbs y.natAbs:ℕ):ℤ)^2≤4*|x^3+y^3| := by
  have eq : x^3+y^3=(x+y)*(x^2-x*y+y^2) := by ring
  have pos : 0≤x^2-x*y+y^2 := by nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
  rw [eq,abs_mul,abs_of_nonneg pos]
  have bound : 3*((max x.natAbs y.natAbs:ℕ):ℤ)^2≤4*(x^2-x*y+y^2) := by
    rw [Nat.cast_max,Int.natCast_natAbs,Int.natCast_natAbs]
    rcases max_choice |x| |y| with h|h
    · rw [h,sq_abs]; nlinarith [sq_nonneg (x-2*y)]
    · rw [h,sq_abs]; nlinarith [sq_nonneg (2*x-y)]
  push_cast at bound ⊢
  linarith only [mul_le_mul_of_nonneg_left bound (abs_nonneg (x+y))]

theorem cusp_square (n D x y z : ℤ) (eq : x^3+y^3+z^3=n*D^3) :
    (3*(x+y)*(x-y))^2=3*(x+y)*(4*n*D^3-4*z^3-(x+y)^3) := by
  linear_combination 12*(x+y)*eq

theorem progression_bijection {p : ℕ} [Fact p.Prime] (inert : p%3=2)
    (a b c d : ZMod p) (ha : a≠0) (hd : d≠0) :
    Function.Bijective (fun k : ZMod p => a*(b+d*k)^3+c) := by
  have powb := InertPrimeCancellation.cube_bijective inert
  have affine : Function.Bijective (fun k : ZMod p => b+d*k) := by
    constructor
    · intro u v e;exact mul_left_cancel₀ hd (add_left_cancel e)
    · intro w;exact ⟨(w-b)/d,by field_simp;ring⟩
  have last : Function.Bijective (fun w : ZMod p => a*w+c) := by
    constructor
    · intro u v e;exact mul_left_cancel₀ ha (add_right_cancel e)
    · intro w;exact ⟨(w-c)/a,by field_simp;ring⟩
  exact last.comp (powb.comp affine)

#print axioms fermat_to_mordell
#print axioms pair_cusp
#print axioms cusp_square
#print axioms progression_bijection
end ThreeCubesResearch.FailureCoordinateFibers

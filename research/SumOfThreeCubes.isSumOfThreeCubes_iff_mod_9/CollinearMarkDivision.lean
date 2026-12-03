import RadialPlaneComposition
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

/-! Order two and order three on the actual Weierstrass-group-valued
Hessian image of a binary cubic, over any field away from 2 and 3. -/
namespace ThreeCubesResearch.CollinearMarkDivision
open WeierstrassCurve.Affine
open ThreeCubesResearch.RadialPlaneComposition

variable {K : Type*} [Field K] [DecidableEq K]

def short (b : K) : WeierstrassCurve.Affine K := ⟨0,0,0,0,b⟩

private theorem regular {x y b : K} (h₂ : (2:K)≠0) (h₃ : (3:K)≠0)
    (hb : b≠0) (eq : y^2=x^3+b) : (short b).Nonsingular x y := by
  rw [nonsingular_iff',equation_iff]
  simp only [short,mul_zero,zero_mul,add_zero,zero_sub,neg_ne_zero]
  refine ⟨eq,?_⟩
  by_cases hx : x=0
  · right
    apply mul_ne_zero h₂
    rintro rfl
    simp_all
  · exact Or.inl (mul_ne_zero h₃ (pow_ne_zero _ hx))

theorem order_two {x y b : K} (h₂ : (2:K)≠0) (p : (short b).Nonsingular x y) :
    addOrderOf (Point.some x y p)=2 ↔ y=0 := by
  have nz := Point.some_ne_zero p
  rw [addOrderOf_eq_prime_iff,and_iff_left nz,two_nsmul,add_eq_zero_iff_eq_neg,Point.neg_some,Point.some.injEq]
  simp only [true_and,short,negY,zero_mul,sub_zero]
  constructor
  · intro h
    apply (mul_eq_zero.mp (show 2*y=0 by linear_combination h)).resolve_left h₂
  · rintro rfl
    simp

theorem order_three {x y b : K} (h₂ : (2:K)≠0) (h₃ : (3:K)≠0)
    (hb : b≠0) (p : (short b).Nonsingular x y) :
    addOrderOf (Point.some x y p)=3 ↔ x*(x^3+4*b)=0 := by
  have nz := Point.some_ne_zero p
  have eq : y^2=x^3+b := by simpa [equation_iff,short] using p.1
  by_cases hy : y=0
  · have two := (order_two h₂ p).mpr hy
    have x0 : x≠0 := by rintro rfl; simp_all
    have rhs : x*(x^3+4*b)≠0 := by
      apply mul_ne_zero x0
      intro h
      have z : (3:K)*b=0 := by rw [hy] at eq; linear_combination h+eq
      exact (mul_ne_zero h₃ hb) z
    simp [two,rhs]
  have nonvert : y≠(short b).negY x y := by
    intro h
    simp [negY,short] at h
    exact (mul_ne_zero h₂ hy) (by linear_combination h)
  let L := (3*x^2)/(2*y)
  have slope : (short b).slope x x y y=L := by
    rw [slope_of_Y_ne rfl nonvert]
    simp [negY,short,L,sub_neg_eq_add,two_mul]
  have tangent : ((short b).addX x x L=x) ↔ x*(x^3+4*b)=0 := by
    have dy : 2*y≠0 := mul_ne_zero h₂ hy
    change (L^2+0*L-0-x-x=x) ↔ _
    simp only [zero_mul,add_zero,sub_zero]
    dsimp [L]
    field_simp [dy]
    constructor
    · intro h
      have z : (3:K)*(x*(x^3+4*b))=0 := by linear_combination -h-12*x*eq
      exact (mul_eq_zero.mp z).resolve_left h₃
    · intro h
      linear_combination -3*h-12*x*eq
  have E : (3:ℕ) • Point.some x y p=0 ↔ Point.some x y p+Point.some x y p = -Point.some x y p := by
    rw [show (3:ℕ)=2+1 by decide,add_nsmul,two_nsmul,one_nsmul,add_eq_zero_iff_eq_neg]
  rw [addOrderOf_eq_prime_iff,and_iff_left nz,E,Point.add_self_of_Y_ne nonvert,Point.neg_some,Point.some.injEq,slope]
  constructor
  · exact fun e => tangent.mp e.1
  · intro h
    have Xeq := tangent.mpr h
    exact ⟨Xeq,by simp only [addY,negAddY,Xeq,sub_self,mul_zero,zero_add]⟩

def doubledOrdinate (f : Form K) (u v : K) : K :=
  2*f.ordinate u v+(f.A*f.D-f.B*f.C)*f.eval u v

omit [DecidableEq K] in
private theorem covariant_equation (f : Form K) (u v : K) :
    (4*doubledOrdinate f u v)^2=(4*f.hess u v)^3+16*f.disc*(f.eval u v)^2 := by
  have e := f.quotient_equation u v
  unfold doubledOrdinate
  unfold Form.disc
  linear_combination 64*e

noncomputable def imagePoint (f : Form K) (u v : K) (h₂ : (2:K)≠0) (h₃ : (3:K)≠0)
    (good : f.disc≠0) (unit : f.eval u v≠0) :
    (short (16*f.disc*(f.eval u v)^2)).Point :=
  Point.some _ _ (regular h₂ h₃
    (mul_ne_zero (mul_ne_zero (by convert pow_ne_zero 4 h₂ using 1; norm_num) good)
      (pow_ne_zero _ unit)) (covariant_equation f u v))

/-- The two exceptional quotient orders applied to the actual Hessian image.
At a unit affine source, using homogeneous input multiplies the short
coordinates by a square and cube and does not change these order tests. -/
theorem image_orders (f : Form K) (u v : K) (h₂ : (2:K)≠0) (h₃ : (3:K)≠0)
    (good : f.disc≠0) (unit : f.eval u v≠0) :
    (addOrderOf (imagePoint f u v h₂ h₃ good unit)=2 ↔ doubledOrdinate f u v=0) ∧
    (addOrderOf (imagePoint f u v h₂ h₃ good unit)=3 ↔
      f.hess u v*((f.hess u v)^3+f.disc*(f.eval u v)^2)=0) := by
  have four : (4:K)≠0 := by convert pow_ne_zero 2 h₂ using 1; norm_num
  have sixteen : (16:K)≠0 := by convert pow_ne_zero 4 h₂ using 1; norm_num
  have Bn := mul_ne_zero (mul_ne_zero sixteen good) (pow_ne_zero 2 unit)
  constructor
  · rw [imagePoint,order_two h₂]
    exact mul_eq_zero.trans (or_iff_right four)
  · rw [imagePoint,order_three h₂ h₃ Bn]
    have h256 : (256:K)≠0 := by convert pow_ne_zero 8 h₂ using 1; norm_num
    constructor
    · intro e
      have z : (256:K)*(f.hess u v*((f.hess u v)^3+f.disc*(f.eval u v)^2))=0 := by
        linear_combination e
      exact (mul_eq_zero.mp z).resolve_left h256
    · intro e
      linear_combination 256*e

def boundaryForm (n b c : K) : Form K := ⟨n,b,c,0⟩

omit [DecidableEq K] in
theorem boundary_polars (n b c : K) :
    let f := boundaryForm n b c
    f.eval 1 0=n ∧ f.disc=c^2*(4*n*c-3*b^2) ∧
    f.hess 1 0=b^2-n*c ∧ doubledOrdinate f 1 0=b*(3*n*c-2*b^2) ∧
    (f.hess 1 0)^3+f.disc*(f.eval 1 0)^2=b^6-3*n*b^4*c+3*n^3*c^3 := by
  dsimp [boundaryForm,Form.eval,Form.disc,Form.hess,doubledOrdinate,Form.ordinate]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

/-- In the plane of an affine mark and a boundary mark, the local order
of the former is tested by the two mixed polars of the two marks. -/
theorem boundary_orders (n b c : K) (h₂ : (2:K)≠0) (h₃ : (3:K)≠0)
    (good : (boundaryForm n b c).disc≠0) (hn : n≠0) :
    let f := boundaryForm n b c
    let P := imagePoint f 1 0 h₂ h₃ good (by rw [(boundary_polars n b c).1]; exact hn)
    (addOrderOf P=2 ↔ b*(3*n*c-2*b^2)=0) ∧
    (addOrderOf P=3 ↔ (b^2-n*c)*(b^6-3*n*b^4*c+3*n^3*c^3)=0) := by
  dsimp only
  obtain ⟨_,_,H,T,S⟩ := boundary_polars n b c
  have h := image_orders (boundaryForm n b c) 1 0 h₂ h₃ good
    (by rw [(boundary_polars n b c).1]; exact hn)
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · rw [T]
  · rw [S,H]

#print axioms order_two
#print axioms order_three
#print axioms image_orders
#print axioms boundary_polars
#print axioms boundary_orders
end ThreeCubesResearch.CollinearMarkDivision

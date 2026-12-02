import Mathlib

/-! An explicit smooth plane quartic parametrizing the possible tangent
centers through a fixed finite source with no coordinate cubing to the target. -/
namespace ThreeCubesResearch.FixedSourceTangentQuartic
variable {K : Type*} [CommRing K]

def A (x y z u v w : K) := x^2*u+y^2*v+z^2*w
def B (x y z u v w : K) := x*u^2+y*v^2+z*w^2
def C (u v w : K) := u^3+v^3+w^3
def quartic (x y z u v w : K) := 3*(B x y z u v w)^2-4*A x y z u v w*C u v w
def gradient (a b c x u : K) := 3*b*x*u-c*x^2-3*a*u^2

section Fields
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem tangent {x y z u v w h : K} (hn : h≠0)
    (point : C (x+h*u) (y+h*v) (z+h*w)=C x y z)
    (plane : (x+h*u)^2*x+(y+h*v)^2*y+(z+h*w)^2*z=C x y z) :
    quartic x y z u v w=0 ∧ 2*h*C u v w= -3*B x y z u v w := by
  have qa : h*(3*A x y z u v w+3*h*B x y z u v w+h^2*C u v w)=0 := by
    dsimp [A,B,C] at point ⊢; linear_combination point
  have qb : h*(2*A x y z u v w+h*B x y z u v w)=0 := by
    dsimp [A,B,C] at plane ⊢; linear_combination plane
  replace qa := (mul_eq_zero.mp qa).resolve_left hn
  replace qb := (mul_eq_zero.mp qb).resolve_left hn
  have qc : h*(2*h*C u v w+3*B x y z u v w)=0 := by linear_combination 2*qa-3*qb
  replace qc := (mul_eq_zero.mp qc).resolve_left hn
  exact ⟨by dsimp [quartic]; linear_combination B x y z u v w*qc-2*C u v w*qb,by linear_combination qc⟩

omit [CharZero K] in
theorem no_line {x y z u v w : K} (n : C x y z≠0)
    (nx : C x y z≠x^3) (ny : C x y z≠y^3) (nz : C x y z≠z^3)
    (dir : u≠0 ∨ v≠0 ∨ w≠0) (a : A x y z u v w=0) (b : B x y z u v w=0)
    (c : C u v w=0) : False := by
  have rel : C x y z*u*v*w=0 := by
    dsimp [A,B,C] at a b c ⊢
    linear_combination (x*v*w+y*u*w+z*u*v)*a-(x*y*w+x*z*v+y*z*u)*b+x*y*z*c
  have null : u=0 ∨ v=0 ∨ w=0 := by simpa [mul_eq_zero,n,or_assoc] using rel
  dsimp [A,B,C] at a b c
  rcases null with rfl|rfl|rfl
  · have vn : v≠0 := by rintro rfl; simp_all [C]
    have wn : w≠0 := by rintro rfl; simp_all [C]
    apply nx
    apply mul_right_cancel₀ (mul_ne_zero vn wn)
    dsimp [C]; linear_combination (y*w+z*v)*a-y*z*b
  · have un : u≠0 := by rintro rfl; simp_all [C]
    have wn : w≠0 := by rintro rfl; simp_all [C]
    apply ny
    apply mul_right_cancel₀ (mul_ne_zero un wn)
    dsimp [C]; linear_combination (x*w+z*u)*a-x*z*b
  · have un : u≠0 := by rintro rfl; simp_all [C]
    have vn : v≠0 := by rintro rfl; simp_all [C]
    apply nz
    apply mul_right_cancel₀ (mul_ne_zero un vn)
    dsimp [C]; linear_combination (x*v+y*u)*a-x*y*b

omit [CharZero K] in
theorem smooth_away_six [NeZero (2:K)] [NeZero (3:K)] {x y z u v w : K} (n : C x y z≠0)
    (nx : C x y z≠x^3) (ny : C x y z≠y^3) (nz : C x y z≠z^3)
    (dir : u≠0 ∨ v≠0 ∨ w≠0) (on : quartic x y z u v w=0) :
    let a := A x y z u v w; let b := B x y z u v w; let c := C u v w;
    gradient a b c x u≠0 ∨ gradient a b c y v≠0 ∨ gradient a b c z w≠0 := by
  dsimp only
  let a := A x y z u v w
  let b := B x y z u v w
  let c := C u v w
  change 3*b^2-4*a*c=0 at on
  by_contra! h
  obtain ⟨hx,hy,hz⟩ := h
  have row (X U : K) (g : gradient a b c X U=0) : 2*c*X=3*b*U := by
    have sq : (2*c*X-3*b*U)^2=0 := by dsimp [gradient] at g; linear_combination -4*c*g+3*U^2*on
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp sq)
  have rx := row x u hx
  have ry := row y v hy
  have rz := row z w hz
  have ec : c=0 := by
    by_contra cn
    have rel : b*c=0 := by
      change B x y z u v w*c=0
      have t : 2*c*B x y z u v w=3*b*C u v w := by dsimp [B,C]; linear_combination u^2*rx+v^2*ry+w^2*rz
      change 2*c*b=3*b*c at t
      change b*c=0
      linear_combination -t
    have eb := (mul_eq_zero.mp rel).resolve_right cn
    simp [eb,cn,NeZero.ne (2:K)] at rx ry rz
    exact n (by simp [C,rx,ry,rz])
  have eb : b=0 := by simpa [ec,NeZero.ne (3:K)] using on
  have ea : a=0 := by
    dsimp only [gradient] at hx hy hz
    change 3*b*x*u-c*x^2-3*a*u^2=0 at hx
    change 3*b*y*v-c*y^2-3*a*v^2=0 at hy
    change 3*b*z*w-c*z^2-3*a*w^2=0 at hz
    rcases dir with un|vn|wn
    · simpa [eb,ec,un,NeZero.ne (3:K)] using hx
    · simpa [eb,ec,vn,NeZero.ne (3:K)] using hy
    · simpa [eb,ec,wn,NeZero.ne (3:K)] using hz
  exact no_line n nx ny nz dir ea eb ec

theorem smooth {x y z u v w : K} (n : C x y z≠0)
    (nx : C x y z≠x^3) (ny : C x y z≠y^3) (nz : C x y z≠z^3)
    (dir : u≠0 ∨ v≠0 ∨ w≠0) (on : quartic x y z u v w=0) :
    let a := A x y z u v w; let b := B x y z u v w; let c := C u v w;
    gradient a b c x u≠0 ∨ gradient a b c y v≠0 ∨ gradient a b c z w≠0 :=
  smooth_away_six n nx ny nz dir on

theorem reconstruct {x y z u v w h : K} (hn : h≠0) (n : C x y z≠0)
    (nx : C x y z≠x^3) (ny : C x y z≠y^3) (nz : C x y z≠z^3)
    (dir : u≠0 ∨ v≠0 ∨ w≠0)
    (point : C (x+h*u) (y+h*v) (z+h*w)=C x y z)
    (plane : (x+h*u)^2*x+(y+h*v)^2*y+(z+h*w)^2*z=C x y z) :
    C u v w≠0 ∧ h= -3*B x y z u v w/(2*C u v w) := by
  obtain ⟨_,mul⟩ := tangent hn point plane
  have cn : C u v w≠0 := by
    intro zero
    have b : B x y z u v w=0 := by simpa [zero] using mul.symm
    have az : h*(2*A x y z u v w+h*B x y z u v w)=0 := by dsimp [A,B,C] at plane ⊢; linear_combination plane
    have a : A x y z u v w=0 := by simpa [b,hn] using az
    exact no_line n nx ny nz dir a b zero
  exact ⟨cn,(eq_div_iff (mul_ne_zero (by norm_num) cn)).mpr (by linear_combination mul)⟩

end Fields

#print axioms tangent
#print axioms no_line
#print axioms smooth
#print axioms reconstruct
end ThreeCubesResearch.FixedSourceTangentQuartic

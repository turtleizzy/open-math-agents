import Mathlib.Tactic

/-! Arithmetic certificates for a conjugate tangent line in a cubic field. -/
namespace ThreeCubesResearch.CubicTraceTangentFields

variable {R : Type*} [CommRing R]

def form (x y z : R) :=
  x^3-6*x*y^2-12*x*y*z+6*x*z^2-2*y^3+6*y^2*z+6*y*z^2+6*z^3

/-- Multiplication by x + y t + z (t² + 2), where t³ + 3t + 2 = 0. -/
def multiplication (x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![x, -2*y-2*z, -2*y+2*z; y, x-z, -y-2*z; z, y, x+z]

theorem multiplication_trace (x y z : R) :
    Matrix.trace ((multiplication x y z)^3)=3*form x y z := by
  simp [multiplication,Matrix.trace,pow_succ,Matrix.mul_apply,Fin.sum_univ_three,form]
  ring

def q₀ (x y z : R) := x^2-2*y^2-4*y*z+2*z^2
def q₁ (x y z : R) := -4*x*y-4*x*z-2*y^2+4*y*z+2*z^2
def q₂ (x y z : R) := -4*x*y+4*x*z+2*y^2+4*y*z+6*z^2
def polar (x y z a b c : R) := q₀ x y z*a+q₁ x y z*b+q₂ x y z*c

theorem polarized (x y z a b c t : R) :
    form (x+t*a) (y+t*b) (z+t*c)=
      form x y z+3*t*polar x y z a b c+3*t^2*polar a b c x y z+t^3*form a b c := by
  simp only [form,polar,q₀,q₁,q₂]; ring

theorem tangent_line (i j : R) : form (j+2*i) i i=j^3+6*i*j^2 := by unfold form; ring

theorem allowed_level (k : ℤ) (hk : k%3≠0) (hd : k%2=1 ∨ 8∣k) :
    ∃ i j : ℤ, form (j+2*i) i i=k := by
  rcases hd with odd|eight
  · by_cases h : k%6=1
    · refine ⟨(k-1)/6,1,?_⟩; rw [tangent_line]; norm_num; omega
    · have h₃ : k%6≠3 := by
        intro e
        exact hk (Int.emod_eq_zero_of_dvd ⟨2*(k/6)+1,by omega⟩)
      have h₅ : k%6=5 := by
        rcases (show k%6=0 ∨ k%6=1 ∨ k%6=2 ∨ k%6=3 ∨ k%6=4 ∨ k%6=5 by omega) with e|e|e|e|e|e <;> omega
      refine ⟨(k+1)/6,-1,?_⟩; rw [tangent_line]; norm_num; omega
  · by_cases h : k%24=8
    · refine ⟨(k-8)/24,2,?_⟩; rw [tangent_line]; norm_num; omega
    · refine ⟨(k+8)/24,-2,?_⟩; rw [tangent_line]; norm_num; omega

private theorem polar_rows : ∀ x y z : ZMod 8, form x y z=0 →
    (4*x≠0 ∨ 4*y≠0 ∨ 4*z≠0) →
    (q₀ x y z=0 ∨ q₀ x y z=4) ∧ q₁ x y z=4 ∧ q₂ x y z=4 := by decide +kernel

private theorem tangent_values : ∀ a b c : ZMod 8, (4*b+4*c=0 ∨ 4*a+4*b+4*c=0) →
    form a b c=0 ∨ 4*form a b c=4 := by decide +kernel

theorem at_two {x y z a b c : ZMod 8} (zero : form x y z=0)
    (primitive : 4*x≠0 ∨ 4*y≠0 ∨ 4*z≠0) (tangent : polar x y z a b c=0) :
    form a b c=0 ∨ 4*form a b c=4 := by
  obtain ⟨h,q,r⟩ := polar_rows _ _ _ zero primitive
  unfold polar at tangent
  rw [q,r] at tangent
  apply tangent_values
  rcases h with h|h
  · left; simpa [h] using tangent
  · right; simpa [h] using tangent

def poly (s t r u : ℤ) := u^3-s*u^2+t*u-r
def discriminant (s t r : ℤ) := s^2*t^2-4*t^3-4*s^3*r-27*r^2+18*s*t*r

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- Bounded enumeration after the planar Hermite bound for the projected integer lattice. -/
theorem short_polynomials : ∀ si : Fin 2, ∀ ti : Fin 21, ∀ ri : Fin 13, ∀ ii : Fin 8,
    let s := (si.val:ℤ)
    let t := (ti.val:ℤ)-10
    let r := (ri.val:ℤ)-6
    let i := (ii.val:ℤ)
    i≠0 → (discriminant s t r=108*i^2 ∨ discriminant s t r= -216*i^2) →
    (∃ xi : Fin 13, poly s t r ((xi.val:ℤ)-6)=0) ∨
    s=0 ∧ ((t= -3 ∧ (r= -6 ∨ r=6)) ∨ (t=3 ∧ (r= -2 ∨ r=2))) ∧
      discriminant s t r= -216*i^2 := by decide +kernel

theorem root_change {t : R} (p : t^3+3*t+2=0) :
    (-t^2-2)^3-3*(-t^2-2)+6=0 := by
  linear_combination (-t^3-3*t+2)*p

theorem trace_direction {t : R} (p : t^3+3*t+2=0) :
    let a := t^2+t+4
    a^3-6*a^2+18*a-36=0 := by
  dsimp
  linear_combination (t^3+3*t^2+6*t+2)*p

theorem gram_minor (g A b c : R) :
    Matrix.det (!![0,0,g; 0,A,b; g,b,c] : Matrix (Fin 3) (Fin 3) R)= -g^2*A := by
  rw [Matrix.det_fin_three]; simp; ring

theorem wild_discriminant (h : R) :
    let a := -(1+h)
    let b := 3*h
    let c := -3*h
    a^2*b^2-4*b^3-4*a^3*c-27*c^2+18*a*b*c=
      -3*h*(h^3-12*h^2+36*h+4) := by dsimp; ring

theorem wild_squareclass (j : R) :
    (3*j-1)^3-12*(3*j-1)^2+36*(3*j-1)+4=9*(3*j^3-15*j^2+21*j-5) := by ring

theorem local_approximation (h u : R) :
    (u^3-(1+h)*u^2+3*h*u-3*h)-(u^3-3*u+3)=(h+1)*(-u^2+3*u-3) := by ring

end ThreeCubesResearch.CubicTraceTangentFields

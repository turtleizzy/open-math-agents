import Dec26GridCubic

/-! A two-term cubic in the pure cubic algebra. Its norm is a pair of cubes
up to a fixed multiplier. Twisting does not remove a linear dependence. -/

namespace ThreeCubesResearch.Hesse
open NormGrid
variable {R : Type*} [CommRing R]

def form (n h k a b c : R) : Vec R :=
  ⟨(h^3+k^3)*a^3+n*b^3+n^2*c^3,3*(h^2*a*b+n*k*c^2)*a,3*(h*b^2+k^2*a*c)*a⟩

def cross (n h k a b c : R) : R := a^3*h*k-n*a*b*c

def left (h k u l : R) : R := h*u-3*k^2*l
def right (h k u l : R) : R := -k*u+3*h^2*l

theorem pair_sum (h k u l : R) :
    left h k u l ^ 3 + right h k u l ^ 3 =
      (h^3-k^3)*(u^3-27*h*k*u*l^2+27*(h^3+k^3)*l^3) := by
  unfold left right
  ring

theorem pair_lin (h k u l : R) :
    h^2*left h k u l + k^2*right h k u l = (h^3-k^3)*u := by
  unfold left right
  ring

set_option maxHeartbeats 1600000 in
theorem norm_form (n h k a b c : R) :
    let f := form n h k a b c
    let l := cross n h k a b c
    N n f = f.r^3-27*h*k*f.r*l^2+27*(h^3+k^3)*l^3 := by
  simp only [form, N, cross]
  ring

theorem form_eq (n h k a b c : R) :
    let f := form n h k a b c
    let l := cross n h k a b c
    left h k f.r l ^ 3 + right h k f.r l ^ 3 = (h^3-k^3)*N n f := by
  dsimp only
  rw [pair_sum, norm_form]

/-- The adjugate gives the plane constraint, including at degenerate twists. -/
theorem relation {n h k d X Y Z s : R} {q f : Vec R}
    (hq : N n q = s^3*(h^3-k^3))
    (hf : NormGrid.mul n q f = ⟨-Z,d,0⟩)
    (hl : h^2*X+k^2*Y = s*(h^3-k^3)*f.r) :
    (s*h)^2*X+(s*k)^2*Y+(adj n q).r*Z=n*(adj n q).t*d := by
  have e : NormGrid.mul n (NormGrid.mul n q f) (adj n q) = sc (N n q) f := by
    apply Vec.ext <;> simp only [NormGrid.mul,adj,N,sc] <;> ring
  rw [hf,hq] at e
  have er := congrArg Vec.r e
  simp only [NormGrid.mul,sc] at er
  linear_combination s^2*hl-er

/-- A norm identity and the accompanying plane on the target surface. -/
theorem section_eq {n h k a b c d Z s : R} {q : Vec R}
    (hq : N n q = s^3*(h^3-k^3))
    (hf : NormGrid.mul n q (form n h k a b c) = ⟨-Z,d,0⟩) :
    let f := form n h k a b c
    let l := cross n h k a b c
    let X := s*left h k f.r l
    let Y := s*right h k f.r l
    X^3+Y^3+Z^3=n*d^3 ∧
    (s*h)^2*X+(s*k)^2*Y+(adj n q).r*Z=n*(adj n q).t*d := by
  dsimp only
  constructor
  · have e := congrArg (N n) hf
    rw [norm_mul,hq] at e
    have es : N n (⟨-Z,d,0⟩ : Vec R) = -Z^3+n*d^3 := by simp only [N]; ring
    rw [es] at e
    linear_combination s^3 * form_eq n h k a b c + e
  · apply relation hq hf
    linear_combination s * pair_lin h k (form n h k a b c).r (cross n h k a b c)

#print axioms section_eq
end ThreeCubesResearch.Hesse

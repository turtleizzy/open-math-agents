import Dec26HesseNorm

/-! Classify the target plane when the source cubic has a stationary zero.
Use the affine coordinates a = 1, b' = h b, c' = k c. -/

namespace ThreeCubesResearch.Hesse
open NormGrid
variable {R : Type*} [CommRing R]

def row (n h k : R) (q : Vec R) (b c : R) : R :=
  (NormGrid.mul n q (form n h k 1 (h*b) (k*c))).t

/-- The last two equations give the two first partial derivatives of the
row equation after removing the constant factors 3h³ and 3k³. -/
structure Stationary (n h k : R) (q : Vec R) (b c : R) : Prop where
  onRow : row n h k q b c = 0
  first : n*q.t*b^2+2*q.r*b+q.s=0
  second : n^2*q.t*c^2+2*n*q.s*c+q.r=0

def gap (n : R) (q : Vec R) : R := q.r^3-n*q.s^3

theorem adj_gap (n : R) (q : Vec R) :
    N n q * gap n q = (adj n q).r^3-n^2*(adj n q).t^3 := by
  simp only [N, gap, adj]
  ring

theorem roots {n h k b c : R} {q : Vec R} (e : Stationary n h k q b c) :
    (n*q.t*b+q.r)^2=(adj n q).r ∧ (n*q.t*c+q.s)^2=(adj n q).t := by
  simp only [adj]
  constructor
  · linear_combination n*q.t*e.first
  · linear_combination q.t*e.second

theorem critical {n h k b c : R} {q : Vec R} (e : Stationary n h k q b c) :
    (h^3+k^3)*N n q+(h^3-k^3)*gap n q =
    2*(h^3*(n*q.t*b+q.r)^3+k^3*(n*(n*q.t*c+q.s)^3)) := by
  have e0 := e.onRow
  simp only [row, NormGrid.mul, form] at e0
  simp only [gap, N]
  linear_combination n^2*q.t^2*e0-3*n*q.t*(n*q.t*b+q.r)*h^3*e.first -
    3*n*q.t*(n*q.t*c+q.s)*k^3*e.second

theorem factor {H K m d p w : R} (h₁ : m*d=p^2-w^2)
    (h₂ : (H+K)*m+(H-K)*d=2*(H*p+K*w)) :
    (m-p-w)*((H+K)*m-(H-K)*(p-w))=0 := by
  linear_combination m*h₂-(H-K)*h₁

theorem alternatives {n h k b c : R} {q : Vec R} (e : Stationary n h k q b c) :
    let p := (n*q.t*b+q.r)^3
    let w := n*(n*q.t*c+q.s)^3
    (N n q - p - w)*((h^3+k^3)*N n q-(h^3-k^3)*(p-w))=0 := by
  dsimp only
  apply factor _ (critical e)
  obtain ⟨hu,hv⟩ := roots e
  rw [adj_gap,←hu,←hv]
  ring

/-- At a stationary zero the plane given by the norm identities has
the coefficients of the tangent plane at one of two explicit points.
The conclusion only uses the equations of the points and their planes. -/
theorem tangent {F : Type*} [Field F] {n h k b c s : F} {q : Vec F}
    (e : Stationary n h k q b c) (hq : N n q=s^3*(h^3-k^3))
    (hne : h^3-k^3 ≠ 0) :
    let u := n*q.t*b+q.r
    let v := n*q.t*c+q.s
    u^2=(adj n q).r ∧ v^2=(adj n q).t ∧
    ((s*h)^3+(-(s*k))^3+(-u)^3=n*v^3 ∨
     (s*h)^3+(s*k)^3+(-u)^3=n*(-v)^3) := by
  obtain ⟨hu,hv⟩ := roots e
  refine ⟨hu,hv,?_⟩
  have a := alternatives e
  dsimp only at a
  rw [hq] at a
  rcases mul_eq_zero.mp a with ha | ha
  · left
    linear_combination ha
  · right
    apply mul_left_cancel₀ hne
    linear_combination ha

#print axioms tangent
end ThreeCubesResearch.Hesse

import Dec29SevenRank

/-! An integral basis for each lattice in the count and the two cross product laws. -/
namespace ThreeCubesResearch.Seven

open Stride FX.Mesh Finset

def primal (N G t g d : ℤ) (x : Vec) : Vec :=
  ![G*x 0,G*(t*x 0+N*x 1),G*(g*x 0+d*N*x 1)+N^2*x 2]

def dual (N G t g d : ℤ) (x : Vec) : Vec :=
  ![N^2*x 0-t*N*x 1+(t*d-g)*G*x 2,N*x 1-d*G*x 2,G*x 2]

variable {N G t g d m j k : ℤ} {x y z : Vec}

theorem primal_sub (N G t g d : ℤ) (x y : Vec) :
    primal N G t g d x-primal N G t g d y=primal N G t g d (x-y) := by
  ext i
  fin_cases i <;> simp [primal] <;> ring

theorem dual_sub (N G t g d : ℤ) (x y : Vec) :
    dual N G t g d x-dual N G t g d y=dual N G t g d (x-y) := by
  ext i
  fin_cases i <;> simp [dual] <;> ring

theorem primal_cross (N G t g d : ℤ) (x y : Vec) :
    cross (primal N G t g d x) (primal N G t g d y) =
      (N*G) • dual N G t g d (cross x y) := by
  ext i
  fin_cases i <;> simp [primal,dual,cross] <;> ring

theorem dual_cross (N G t g d : ℤ) (x y : Vec) :
    cross (dual N G t g d x) (dual N G t g d y) =
      N • primal N G t g d (cross x y) := by
  ext i
  fin_cases i <;> simp [primal,dual,cross] <;> ring

theorem dot_basis (N G t g d : ℤ) (x y : Vec) :
    dot (dual N G t g d x) (primal N G t g d y)=N^2*G*dot x y := by
  simp [primal,dual,dot]
  ring

theorem primal_det (N G t g d : ℤ) (x y z : Vec) :
    det (primal N G t g d x) (primal N G t g d y) (primal N G t g d z)=
      G^2*N^3*det x y z := by
  unfold det
  rw [primal_cross,show ∀ a : ℤ, ∀ u v : Vec, dot (a • u) v=a*dot u v by intros;simp [dot];ring,
    dot_basis]
  ring

theorem dual_det (N G t g d : ℤ) (x y z : Vec) :
    det (dual N G t g d x) (dual N G t g d y) (dual N G t g d z)=
      G*N^3*det x y z := by
  unfold det
  rw [dual_cross,show ∀ a : ℤ, ∀ u v : Vec, dot (a • u) v=a*dot v u by intros;simp [dot];ring,
    dot_basis]
  simp [dot]
  ring

theorem dual_congr (N G t g d : ℤ) (x : Vec) (v : Vec) (e : v=dual N G t g d x) :
    G∣v 2 ∧ N∣v 1+v 2*d ∧ N^2∣v 0+v 1*t+v 2*g := by
  subst v
  exact ⟨⟨x 2,rfl⟩,⟨x 1,by simp [dual];ring⟩,⟨x 0,by simp [dual];ring⟩⟩

theorem taylor_point {s u : ℤ} (l : N∣s-t) (r : N^2∣u-(g+(s-t)*d))
    (a : N^2∣j-s*m) (b : N^2∣k-G*m*u) :
    ∃ x, ![G*m,G*j,k]=primal N G t g d x := by
  obtain ⟨o,ho⟩ := l
  obtain ⟨p,hp⟩ := r
  obtain ⟨q,hq⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨![m,o*m+N*q,v+G*m*p-G*d*q],?_⟩
  ext i
  fin_cases i <;> simp [primal]
  · left; linear_combination m*ho+hq
  · linear_combination hv+G*m*hp+G*m*d*ho

#print axioms primal_cross
#print axioms dual_cross
#print axioms primal_det
#print axioms dual_det
#print axioms taylor_point

end ThreeCubesResearch.Seven

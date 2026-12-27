import Dec26GCMatrix

/-! A small transverse norm on every admissible determinant level. -/

namespace ThreeCubesResearch.Dec27GE.Transverse

open Matrix ThreeCubesResearch.Dec26GCMatrix

def U (x y z a b : ℤ) : Mat :=
  !![a,y-b,x-y+z; -x-y+z,-y+z+b,-y-z-a; -z-a-b,-x,y-z-a-b]

def Q (a b : ℤ) : ℤ := a^2+a*b+b^2
def mark (x y z a : ℤ) : ℤ := 2*x-y-z-2*a
def form (x y z t u : ℤ) : ℤ :=
  12*x*y*z+3*(t*x^2+u*y^2-(t+u)*z^2)+t*u*(t+u)

set_option maxHeartbeats 800000

theorem traces (x y z a b : ℤ) :
    let W := U x y z a b
    W.trace=0 ∧ (W*M 1 0 0).trace=0 ∧ (W*M 0 1 0).trace=0 ∧
    (W*M 0 0 1).trace=0 ∧ (W*W).trace=2*Q a b := by
  simp [U, M, Q, trace_fin_three]
  repeat' first | constructor | ring

theorem coordinates (W : Mat) (ht : W.trace=0)
    (hx : (W*M 1 0 0).trace=0) (hy : (W*M 0 1 0).trace=0)
    (hz : (W*M 0 0 1).trace=0) :
    ∃ x y z a b : ℤ, W=U x y z a b := by
  refine ⟨-W 2 1, -W 0 0 - W 1 1 - W 2 0, -W 2 0 - W 0 0 -
     (-W 0 0 - W 1 1 - W 2 0 - W 0 1), W 0 0, -W 0 0 - W 1 1 - W 2 0 - W 0 1, ?_⟩
  simp [M, trace_fin_three, mul_apply, Fin.sum_univ_three] at ht hx hy hz
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U] <;> omega

theorem form_eq (x y z a b : ℤ) :
    4*(U x y z a b).det = form x y z (mark x y z a) (mark y x z b) := by
  simp [U, form, mark, det_fin_three]
  ring

theorem direction (x r : ℤ) :
    (U x (65*r) (19*r) (-24*r) (57*r)).det = x^3 ∧
    Q (-24*r) (57*r)=2457*r^2 := by
  simp [U, Q, det_fin_three]
  constructor <;> ring

theorem first_move (x x' y z t u : ℤ)
    (h : t*(x+x') = -4*y*z) :
    form x y z t u = form x' y z t u := by
  unfold form
  linear_combination 3*(x-x')*h

theorem second_move (x y z t u u' : ℤ)
    (h : t*(u+u'+t) = -3*(y^2-z^2)) :
    form x y z t u = form x y z t u' := by
  unfold form
  linear_combination (u-u')*h

theorem affine (x y a b : ℤ) :
    (U x y (b-x) a b).det =
      3*(2*a+b)*(b-y)*x+y^3-3*a^2*b+2*a^2*y-6*a*b^2+5*a*b*y-b^2*y := by
  simp [U, det_fin_three]
  ring

theorem zero_iff (a b : ℤ) : Q a b = 0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro h
    unfold Q at h
    have hb : b=0 := by nlinarith [sq_nonneg (2*a+b)]
    subst b
    simp_all
  · rintro ⟨rfl,rfl⟩
    rfl

theorem cube_case (x y z : ℤ) : (U x y z 0 0).det=x^3+y^3+z^3 := by
  simp [U, det_fin_three]
  ring

theorem small (n : ℤ) (hn : n%9 ≠ 4 ∧ n%9 ≠ 5) :
    ∃ x y z a b : ℤ, (U x y z a b).det=n ∧ (Q a b=1 ∨ Q a b=3 ∨ Q a b=9) := by
  have h : n=3*(n/3) ∨ n=11-9*((11-n)/9) ∨ n=9*((11+n)/9)-11 ∨
      n = -17-9*((-17-n)/9) ∨ n=9*((n-17)/9)+17 := by omega
  rcases h with h|h|h|h|h
  · refine ⟨n/3, 0, 1-n/3, 0, 1, ?_, by decide⟩
    rw [affine]
    linear_combination -h
  · refine ⟨(11-n)/9, 2, 1-(11-n)/9, 1, 1, ?_, by decide⟩
    rw [affine]
    linear_combination -h
  · refine ⟨-((11+n)/9), -2, -1- -((11+n)/9), -1, -1, ?_, by decide⟩
    rw [affine]
    linear_combination -h
  · refine ⟨(-17-n)/9, -2, -3-(-17-n)/9, 3, -3, ?_, by decide⟩
    rw [affine]
    linear_combination -h
  · refine ⟨-((n-17)/9), 2, 3- -((n-17)/9), -3, 3, ?_, by decide⟩
    rw [affine]
    linear_combination -h

theorem small_matrix (n : ℤ) (hn : n%9 ≠ 4 ∧ n%9 ≠ 5) :
    ∃ W : Mat, W.det=n ∧ W.trace=0 ∧ (W*M 1 0 0).trace=0 ∧
       (W*M 0 1 0).trace=0 ∧ (W*M 0 0 1).trace=0 ∧
       ((W*W).trace=2 ∨ (W*W).trace=6 ∨ (W*W).trace=18) := by
  obtain ⟨x,y,z,a,b,hd,hq⟩ := small n hn
  obtain ⟨ht,hx,hy,hz,he⟩ := traces x y z a b
  refine ⟨U x y z a b,hd,ht,hx,hy,hz,?_⟩
  rw [he]
  omega

end ThreeCubesResearch.Dec27GE.Transverse

#print axioms ThreeCubesResearch.Dec27GE.Transverse.coordinates
#print axioms ThreeCubesResearch.Dec27GE.Transverse.direction
#print axioms ThreeCubesResearch.Dec27GE.Transverse.form_eq
#print axioms ThreeCubesResearch.Dec27GE.Transverse.first_move
#print axioms ThreeCubesResearch.Dec27GE.Transverse.second_move
#print axioms ThreeCubesResearch.Dec27GE.Transverse.small_matrix

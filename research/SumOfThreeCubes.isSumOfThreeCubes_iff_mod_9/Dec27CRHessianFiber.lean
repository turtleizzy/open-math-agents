import Dec27CRHessianNormBack

/-! The first inverse equation in the Hessian chart is equivalent to a
    cubic norm condition on a ratio of pair sums. -/
namespace ThreeCubesResearch.CRHessian.Fiber

open NormGrid
variable (x y z h t u : ℚ)

def delta : E := ⟨(3*y-x-z)^2+2*(x+z)^2,-3*(x+z),0⟩
def gamma (a y h t u : ℚ) : E := ⟨a*h+3*y-a,-a*t,-a*u⟩
def left : ℚ := 9*(x*(x+z)^2-2*y*(x+z)^2+3*y^2*(x+z)-3*y^3)
def lin : E := ⟨(x+z)*(x-y)+y^2,-y,0⟩

theorem delta_norm {n : ℚ} (e : x^3+y^3+z^3=n) :
    N n (delta x y z)=left x y z*left z y x := by
  rw [←e]
  simp only [N,delta,left]
  ring

theorem lin_norm {n : ℚ} (e : x^3+y^3+z^3=n) :
    (x+z)*left x y z*N n (thetaSub z)=9*(x+y)*N n (lin x y z) := by
  rw [←e,norm_theta]
  simp only [N,lin,left]
  ring

theorem fiber_identity (n : ℚ) :
    N n (gamma (x+z) y h t u)-tr (mul n (delta x y z) (gamma (x+z) y h t u))-
      (left x y z+left z y x) =
    3*(x+z)^2*(3*C n h t u*y-3*n*u - (C n h t u+2*h+j n h t u)*(x+z)) := by
  simp only [N,tr,mul,gamma,delta,left,C,j,M]
  ring

theorem gamma_surjective (a y : ℚ) (pa : a≠0) (H : E) :
    ∃ h t u, gamma a y h t u=H := by
  refine ⟨(H.r-3*y+a)/a,-H.s/a,-H.t/a,?_⟩
  apply Vec.ext <;> simp only [gamma] <;> field_simp
  ring

def First (n x y z h t u : ℚ) : Prop :=
  3*C n h t u*y=3*n*u+(C n h t u+2*h+j n h t u)*(x+z)

theorem eq_trace (n : ℚ) (pa : x+z≠0) :
    First n x y z h t u ↔
    N n (gamma (x+z) y h t u)=tr (mul n (delta x y z) (gamma (x+z) y h t u))+
      (left x y z+left z y x) := by
  unfold First
  have eq := fiber_identity x y z h t u n
  constructor
  · intro f
    linear_combination eq+3*(x+z)^2*f
  · intro f
    apply mul_left_cancel₀ (show 3*(x+z)^2≠0 by positivity)
    linear_combination f-eq

theorem norm_pair {n : ℚ} (hn : ∀ b : ℚ, b^3≠n) (e : x^3+y^3+z^3=n) (pa : x+z≠0) :
    NN n (left x y z) ↔ NN n (9*(x+y)/(x+z)) := by
  have pz : N n (thetaSub z) ≠ 0 := by rw [norm_theta]; exact sub_ne_zero.mpr (hn z).symm
  have pm : N n (lin x y z) ≠ 0 := by
    intro h
    have he := vanishing hn _ h
    have hr : (x+z)*(x-y)+y^2=0 := congrArg Vec.r he
    have hs : -y=0 := congrArg Vec.s he
    have hy : y=0 := by linear_combination -hs
    have hx : x=0 := (mul_eq_zero.mp (show (x+z)*x=0 by simpa [hy] using hr)).resolve_left pa
    exact hn z (by simpa [hx,hy] using e)
  have ns : NN n (N n (thetaSub z)) := ⟨_,rfl⟩
  have nm : NN n (N n (lin x y z)) := ⟨_,rfl⟩
  have eq := lin_norm x y z e
  constructor
  · intro h
    have a := (h.prod ns).quot nm pm
    rwa [show left x y z*N n (thetaSub z)/N n (lin x y z)=9*(x+y)/(x+z) by
      apply (div_eq_div_iff pm pa).mpr
      linear_combination eq] at a
  · intro h
    have a := (h.prod nm).quot ns pz
    rwa [show 9*(x+y)/(x+z)*N n (lin x y z)/N n (thetaSub z)=left x y z by
      rw [div_mul_eq_mul_div,div_div]
      apply (div_eq_iff (mul_ne_zero pa pz)).mpr
      linear_combination -eq] at a

theorem first_iff {n : ℚ} (hn : ∀ b : ℚ, b^3≠n) (e : x^3+y^3+z^3=n) (pa : x+z≠0) :
    (∃ h t u, First n x y z h t u) ↔ NN n (9*(x+y)/(x+z)) := by
  have pd : N n (delta x y z)≠0 := by
    intro h
    have he : -3*(x+z)=0 := congrArg Vec.s (vanishing hn _ h)
    exact pa (by linear_combination -he/3)
  rw [←norm_pair x y z hn e pa,
    ←trace_iff_norm hn _ _ _ (delta_norm x y z e) pd]
  constructor
  · rintro ⟨h,t,u,f⟩
    exact ⟨_,(eq_trace x y z h t u n pa).mp f⟩
  · rintro ⟨H,f⟩
    obtain ⟨h,t,u,rfl⟩ := gamma_surjective (x+z) y pa H
    exact ⟨h,t,u,(eq_trace x y z h t u n pa).mpr f⟩

#print axioms delta_norm
#print axioms lin_norm
#print axioms fiber_identity
#print axioms gamma_surjective
#print axioms eq_trace
#print axioms norm_pair
#print axioms first_iff
end ThreeCubesResearch.CRHessian.Fiber

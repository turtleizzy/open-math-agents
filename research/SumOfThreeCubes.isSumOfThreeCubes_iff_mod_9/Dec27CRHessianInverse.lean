import Dec27CRHessianFiber
import Dec27CRHessianIdentity

/-! Relate the norm condition to both original ratios. -/
namespace ThreeCubesResearch.CRHessian.Fiber

open NormGrid
variable (n x y z h t u : ℚ)

def Second : Prop :=
  3*(1+j n h t u)*y=3*n*A h t u-Q h (C n h t u) (j n h t u)*(x+z)

def quadratic (n x y z : ℚ) (H : E) : Prop :=
  (mul n (delta x y z) (adj n H)).r+(left x y z+left z y x)*H.r+
    ((3*y-x-z)^2+2*(x+z)^2)^2=0

theorem second_iff (pa : x+z≠0) (f : First n x y z h t u) :
    Second n x y z h t u ↔ quadratic n x y z (gamma (x+z) y h t u) := by
  unfold quadratic
  have term : (mul n (delta x y z) (adj n (gamma (x+z) y h t u))).r+
      (left x y z+left z y x)*(gamma (x+z) y h t u).r+
      ((3*y-x-z)^2+2*(x+z)^2)^2=
    (x+z)^3*(3*(1+j n h t u)*y-(3*n*A h t u-Q h (C n h t u) (j n h t u)*(x+z))) := by
    simp only [mul,delta,gamma,adj,left,A,Q]
    unfold First at f
    unfold C at f ⊢
    linear_combination (x+z)^2*(3*y-x-z)*f
  rw [term,mul_eq_zero,or_iff_right (pow_ne_zero 3 pa),sub_eq_zero]
  rfl

def Hit (n x y z h t u : ℚ) : Prop :=
  G h (C n h t u) (j n h t u)*(x+z)=3*n*W n h t u ∧
  G h (C n h t u) (j n h t u)*y=n*V n h t u

theorem hit_iff (hg : G h (C n h t u) (j n h t u)≠0) :
    Hit n x y z h t u ↔ First n x y z h t u ∧ Second n x y z h t u := by
  unfold Hit First Second
  constructor
  · rintro ⟨a,b⟩
    constructor
    · apply mul_left_cancel₀ hg
      simp only [G,V,W,P] at a b ⊢
      linear_combination 3*C n h t u*b-(C n h t u+2*h+j n h t u)*a
    · apply mul_left_cancel₀ hg
      simp only [G,V,W] at a b ⊢
      linear_combination 3*(1+j n h t u)*b+Q h (C n h t u) (j n h t u)*a
  · rintro ⟨a,b⟩
    unfold G V W P
    constructor
    · linear_combination - (1+j n h t u)*a+C n h t u*b
    · apply mul_left_cancel₀ (show (3:ℚ)≠0 by decide)
      linear_combination Q h (C n h t u) (j n h t u)*a+
        (C n h t u+2*h+j n h t u)*b

theorem hit_norm (hn : ∀ b : ℚ, b^3≠n) (e : x^3+y^3+z^3=n)
    (hg : G h (C n h t u) (j n h t u)≠0) (q : Hit n x y z h t u) :
    NN n (9*(x+y)/(x+z)) ∧ NN n (9*(z+y)/(x+z)) := by
  have p : x+z≠0 := by
    intro k
    apply hn y
    linear_combination e-(x^2-x*z+z^2)*k
  have f := ((hit_iff n x y z h t u hg).mp q).1
  constructor
  · exact (first_iff x y z hn e p).mp ⟨h,t,u,f⟩
  · rw [add_comm x z]
    exact (first_iff z y x hn (by linear_combination e) (by rw [add_comm]; exact p)).mp
      ⟨h,t,u,by simpa only [First,add_comm z x] using f⟩

theorem square_aux {g w v l : ℚ} (hn : n≠0) (e : x^3+y^3+z^3=n)
    (f : l^2+108*n^2*w^3+16*n^2*v^3=16*g^3)
    (a : g*(x+z)=3*n*w) (b : g*y=n*v) :
    l^2=(6*g*(x-z))^2*w := by
  apply mul_left_cancel₀ hn
  linear_combination n*f-16*g^3*e+
    (4*((g*(x+z))^2+(g*(x+z))*(3*n*w)+(3*n*w)^2)+12*g^2*(x-z)^2)*a+
    16*((g*y)^2+(g*y)*(n*v)+(n*v)^2)*b

theorem hit_square (hn : n≠0) (e : x^3+y^3+z^3=n) (d : x≠z)
    (hg : G h (C n h t u) (j n h t u)≠0) (q : Hit n x y z h t u) :
    ∃ w : ℚ, W n h t u=w^2 := by
  have k := square_aux n x y z hn e (relation n h t u) q.1 q.2
  refine ⟨Z h (C n h t u) (j n h t u) (L n t u) /
    (6*G h (C n h t u) (j n h t u)*(x-z)),?_⟩
  rw [div_pow,k]
  have d' := sub_ne_zero.mpr d
  field_simp

#print axioms second_iff
#print axioms hit_iff
#print axioms hit_norm
#print axioms square_aux
#print axioms hit_square
end ThreeCubesResearch.CRHessian.Fiber

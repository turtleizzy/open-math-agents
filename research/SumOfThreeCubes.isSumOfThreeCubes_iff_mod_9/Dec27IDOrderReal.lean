import Dec27IDOrderAdj

/-! A norm and its adjoint cannot both have nonzero quadratic coefficient
in the middle interval of the real embedding, provided A is nonnegative. -/

namespace ThreeCubesResearch.ID.Order

def evalAt {R : Type*} [CommRing R] (t a b c : R) : R := a+b*t+c*t^2

theorem real_product (A B t a b c : ℝ) (ht : t^3+A*t+B=0) :
    evalAt t a b c * evalAt t (u A B a b c) (v B a b c) (w A a b c)=norm A B a b c := by
  unfold evalAt u v w norm
  rw [show B= -t^3-A*t by linarith]
  ring

theorem real_ineq (A B t a b c : ℝ) (ht : t^3+A*t+B=0) (ha : 0≤A) :
    ((A+3*t^2)*c-evalAt t a b c)^2 ≤
    4*evalAt t (u A B a b c) (v B a b c) (w A a b c) := by
  unfold evalAt u v w
  rw [show B= -t^3-A*t by linarith]
  apply sub_nonneg.mp
  rw [show 4*((a-A*c)^2+A*b^2+(-t^3-A*t)*b*c+
      (-(-t^3-A*t)*c^2-a*b)*t+(A*c^2-a*c+b^2)*t^2) -
      ((A+3*t^2)*c-(a+b*t+c*t^2))^2 =
      3*(a-b*t-A*c)^2+4*A*(b-c*t)^2 by ring]
  positivity

theorem interval (c : ℤ) (H r N : ℝ) (hH : 0<H) (hr : 0<r)
    (hi : r*(H*c-r)^2 ≤ 4*N) (hl : 9*N<r*H^2) (hu : 3*r<H) : c=0 := by
  by_contra hc
  have ht : 4*H^2 ≤ 9*(H*c-r)^2 := by
    rcases lt_or_gt_of_ne hc with hc|hc
    · have he : (c:ℝ) ≤ -1 := by exact_mod_cast (show c ≤ -1 by omega)
      have hle : 3*(H*c-r) ≤ -2*H := by nlinarith [mul_le_mul_of_nonneg_left he hH.le]
      nlinarith [mul_self_le_mul_self (show 0≤2*H by positivity)
        (show 2*H ≤ -(3*(H*c-r)) by linarith)]
    · have he : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
      have hle : 2*H ≤ 3*(H*c-r) := by nlinarith [mul_le_mul_of_nonneg_left he hH.le]
      nlinarith [mul_self_le_mul_self (show 0≤2*H by positivity) hle]
  linarith [mul_le_mul_of_nonneg_left ht hr.le]

theorem norm_interval (A B t a b : ℝ) (c : ℤ) (ht : t^3+A*t+B=0) (ha : 0≤A)
    (hH : 0<A+3*t^2) (hr : 0<evalAt t a b c)
    (hl : 9*norm A B a b c<evalAt t a b c*(A+3*t^2)^2)
    (hu : 3*evalAt t a b c<A+3*t^2) : c=0 := by
  apply interval c _ _ _ hH hr _ hl hu
  have hi := mul_le_mul_of_nonneg_left (real_ineq A B t a b c ht ha) hr.le
  linarith only [hi,real_product A B t a b c ht]

#print axioms real_product
#print axioms real_ineq
#print axioms interval
#print axioms norm_interval
end ThreeCubesResearch.ID.Order

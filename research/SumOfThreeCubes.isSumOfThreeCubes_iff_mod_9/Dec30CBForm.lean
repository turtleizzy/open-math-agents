import Dec30NXToric

/-! A quadratic pencil above a toric row and its factored level form. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2100000

variable {n a b c d u v g x y z : ℤ}

def H (u v : ℤ) := u^2+u*v+v^2
def A (a b u v : ℤ) := a*H u v-(a-b)*v^2
def B (a b u v : ℤ) := b*H u v+(a-b)*u^2
def L (a b u v : ℤ) := (2*a+b)*u+(a+2*b)*v
def J (a b u v : ℤ) := a*u^3-b*v^3
def form (n a b u v : ℤ) := n*a*b*H u v^2+(a-b)*J a b u v*L a b u v

theorem basic :
    A a b u v-B a b u v=(a-b)*u*v ∧
    (u+v)*A a b u v-v*B a b u v=a*u*H u v ∧
    (u+v)*B a b u v-u*A a b u v=b*v*H u v := by
  unfold A B H
  constructor
  · ring
  constructor <;> ring

theorem level (p : Row n a b c d) (u v : ℤ) :
    A a b u v^3+B a b u v^3+(d*H u v)^3=H u v*form n a b u v := by
  unfold A B form H J L
  linear_combination -(u^2+u*v+v^2)^3*p.cube+a*b*(u^2+u*v+v^2)^3*p.level

theorem hpos (e : IsCoprime u v) : 0<H u v := by
  have q : 0<u^2+v^2 := by
    rcases eq_or_ne u 0 with rfl|i
    · have : v≠0 := by
        rintro rfl
        obtain ⟨j,k,r⟩ := e
        simp at r
      positivity
    positivity
  unfold H
  nlinarith [sq_nonneg (u+v)]

theorem hcop (e : IsCoprime u v) : IsCoprime (H u v) (u*v) := by
  have i : IsCoprime (H u v) u := by
    rw [show H u v=v^2+(u+v)*u by unfold H;ring]
    exact e.symm.pow_left.add_mul_right_left _
  have j : IsCoprime (H u v) v := by
    rw [show H u v=u^2+(u+v)*v by unfold H;ring]
    exact e.pow_left.add_mul_right_left _
  exact i.mul_right j

structure Hit (n a b d u v g : ℤ) : Prop where
  dir : IsCoprime u v
  nz : g≠0
  da : g ∣ A a b u v
  db : g ∣ B a b u v
  dz : g ∣ d*H u v
  test : H u v*form n a b u v=n*g^3

theorem Hit.solve (p : Row n a b c d) (w : Hit n a b d u v g) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n ∧
      A a b u v=g*x ∧ B a b u v=g*y ∧ d*H u v=g*z := by
  obtain ⟨x,hx⟩ := w.da
  obtain ⟨y,hy⟩ := w.db
  obtain ⟨z,hz⟩ := w.dz
  refine ⟨x,y,z,?_,hx,hy,hz⟩
  have q := (level p u v).trans w.test
  rw [hx,hy,hz] at q
  apply mul_left_cancel₀ (pow_ne_zero 3 w.nz)
  linear_combination q

#print axioms level
#print axioms Hit.solve

end ThreeCubesResearch.Bridge

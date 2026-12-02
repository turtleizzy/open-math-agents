import CubicGapExceptionalContraction
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform exact inequalities behind the forward contraction. -/
namespace ThreeCubesResearch.CubicGapExceptionalHeight
open CubicGapExceptionalContraction

def height (x y : ℤ) := max |x| |y|
def mass (a b c : ℤ) := |a|+|b|+|c|
def quadratic (a b c x y : ℤ) := a*x^2+b*x*y+c*y^2

theorem nonnegative (x y : ℤ) : 0≤height x y := (abs_nonneg x).trans (le_max_left ..)

private theorem lin_le (a b x y : ℤ) : |a*x+b*y|≤(|a|+|b|)*height x y := by
  calc |a*x+b*y| ≤ |a*x|+|b*y| := abs_add_le ..
       _ = |a| * |x|+|b| * |y| := by simp only [abs_mul]
       _ ≤ |a| * height x y+|b| * height x y := by
         unfold height; gcongr <;> first | exact le_max_left .. | exact le_max_right ..
       _ = _ := by ring

theorem cubic_le (a b c d x y : ℤ) : |cubic a b c d x y|≤(|a|+|b|+|c|+|d|)*(height x y)^3 := by
  let H := height x y
  have hp : 0≤H := nonnegative ..
  have hx : |x|≤H := le_max_left ..
  have hy : |y|≤H := le_max_right ..
  unfold cubic
  calc _ ≤ |a*x^3|+|b*x^2*y|+|c*x*y^2|+|d*y^3| := by
         apply (abs_add_le ..).trans; gcongr
         apply (abs_add_le ..).trans; gcongr
         exact abs_add_le ..
       _ = |a| * |x|^3+|b| * |x|^2*|y|+|c| * |x| * |y|^2+|d| * |y|^3 := by simp [abs_mul]
       _ ≤ |a| * H^3+|b| * H^2*H+|c| * H*H^2+|d| * H^3 := by gcongr <;> positivity
       _ = _ := by dsimp [H]; ring

private theorem quad_le (a b c s t : ℤ) : |quadratic a b c s t|≤mass a b c*height s t^2 := by
  let H := height s t
  have hp : 0≤H := nonnegative ..
  have hs : |s|≤H := le_max_left ..
  have ht : |t|≤H := le_max_right ..
  unfold quadratic
  calc _ ≤ |a*s^2|+|b*s*t|+|c*t^2| := by
         apply (abs_add_le ..).trans; gcongr; exact abs_add_le ..
       _ = |a| * |s|^2+|b| * |s| * |t|+|c| * |t|^2 := by simp [abs_mul]
       _ ≤ |a| * H^2+|b| * H*H+|c| * H^2 := by gcongr <;> positivity
       _ = _ := by dsimp [H,mass]; ring

private theorem row (a b c d e f s t x y : ℤ) :
    |quadratic a b c s t*x + quadratic d e f s t*y| ≤
      (mass a b c+mass d e f)*(height s t)^2*height x y := by
  apply (lin_le ..).trans
  rw [add_mul (mass a b c)]
  exact mul_le_mul_of_nonneg_right (add_le_add (quad_le ..) (quad_le ..)) (nonnegative ..)

theorem matrix_le (a b c d k : ℤ) : ∃ D : ℤ, 0<D ∧ ∀ s t x y : ℤ,
    height (linear₁ a b c d k s t x y) (linear₂ a b c d k s t x y)≤
      D*(height s t)^2*height x y := by
  let A := mass (c-3*a*k) (b*k+3*d) (2*c*k)+mass (-2*b*k) (-(3*a*k+c)*k) (-(b*k-3*d)*k)
  let B := mass 0 (-6*k*a) (-2*k*b)+mass (2*c) (6*d) 0
  refine ⟨max A B+1,?_,?_⟩
  · have non : 0≤A := by dsimp [A,mass]; positivity
    have le : A≤max A B := le_max_left ..
    omega
  · intro s t x y
    apply max_le
    · have eq : linear₁ a b c d k s t x y =
          quadratic (c-3*a*k) (b*k+3*d) (2*c*k) s t*x+
          quadratic (-2*b*k) (-(3*a*k+c)*k) (-(b*k-3*d)*k) s t*y := by
        unfold linear₁ quadratic; ring
      rw [eq]
      apply (row ..).trans
      have ha : A≤max A B+1 := by have := le_max_left A B; omega
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (sq_nonneg _)) (nonnegative ..)
    · have eq : linear₂ a b c d k s t x y = quadratic 0 (-6*k*a) (-2*k*b) s t*x+
          quadratic (2*c) (6*d) 0 s t*y := by unfold linear₂ quadratic; ring
      rw [eq]
      apply (row ..).trans
      have hb : B≤max A B+1 := by have := le_max_right A B; omega
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) (nonnegative ..)

theorem scale_height (g x y : ℤ) : height (g*x) (g*y)=|g| * height x y := by
  simp [height,abs_mul,mul_max_of_nonneg _ _ (abs_nonneg g)]

/-- A content factor of order the cube of the shift height dominates the
quadratic matrix entries by an entire power of that height. -/
theorem content_height (a b c d k : ℤ) : ∃ D : ℤ, 0<D ∧ ∀ s t x y g u v G : ℤ,
    0<height s t → 0≤G → (height s t)^3≤G*|g| →
    linear₁ a b c d k s t x y=g*u → linear₂ a b c d k s t x y=g*v →
    height s t*height u v≤G*D*height x y := by
  obtain ⟨D,dp,bd⟩ := matrix_le a b c d k
  refine ⟨D,dp,?_⟩
  intro s t x y g u v G sp gp h e₁ e₂
  have q := bd s t x y
  rw [e₁,e₂,scale_height] at q
  have eqn : (height s t*height u v)*(height s t)^2≤(G*D*height x y)*(height s t)^2 := by
    calc _ = (height s t)^3*height u v := by ring
         _ ≤ G*|g| * height u v := mul_le_mul_of_nonneg_right h (nonnegative ..)
         _ = G*(|g| * height u v) := by ring
         _ ≤ G*(D*height s t^2*height x y) := mul_le_mul_of_nonneg_left q gp
         _ = _ := by ring
  exact le_of_mul_le_mul_right eqn (sq_pos_of_pos sp)

/-- After any fixed linear product-to-third-parameter map, the numerator of
the upper bound for the output cubic loses the cube of the shift height. -/
theorem cubic_contraction (a b c d k i j l m : ℤ) :
    ∃ K : ℤ, 0<K ∧ ∀ s t x y g u v G : ℤ, 0<height s t → 0≤G →
      (height s t)^3≤G*|g| →
      linear₁ a b c d k s t x y=g*u → linear₂ a b c d k s t x y=g*v →
      (height s t)^3*|cubic a b c d (i*u+j*v) (l*u+m*v)| ≤ K*G^3*(height x y)^3 := by
  obtain ⟨D,dp,bd⟩ := content_height a b c d k
  let T := |i|+|j|+|l|+|m|+1
  let C := |a|+|b|+|c|+|d|+1
  have tp : 0<T := by dsimp [T]; positivity
  have cp : 0<C := by dsimp [C]; positivity
  refine ⟨C*(T*D)^3,by positivity,?_⟩
  intro s t x y g u v G sp gp hh f₁ f₂
  have bound := bd s t x y g u v G sp gp hh f₁ f₂
  have p : height (i*u+j*v) (l*u+m*v)≤T*height u v := by
    apply max_le
    · apply (lin_le ..).trans; apply mul_le_mul_of_nonneg_right _ (nonnegative ..)
      dsimp [T]; linarith [abs_nonneg l,abs_nonneg m]
    · apply (lin_le ..).trans; apply mul_le_mul_of_nonneg_right _ (nonnegative ..)
      dsimp [T]; linarith [abs_nonneg i,abs_nonneg j]
  have h := cubic_le a b c d (i*u+j*v) (l*u+m*v)
  have jh : height s t*height (i*u+j*v) (l*u+m*v)≤T*(G*D*height x y) := by
    calc _ ≤ height s t*(T*height u v) := mul_le_mul_of_nonneg_left p sp.le
         _ = T*(height s t*height u v) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left bound tp.le
  calc _ ≤ (height s t)^3*((|a|+|b|+|c|+|d|)*(height (i*u+j*v) (l*u+m*v))^3) :=
         mul_le_mul_of_nonneg_left h (pow_nonneg sp.le _)
       _ ≤ (height s t)^3*(C*(height (i*u+j*v) (l*u+m*v))^3) := by
         apply mul_le_mul_of_nonneg_left _ (pow_nonneg sp.le _)
         apply mul_le_mul_of_nonneg_right _ (pow_nonneg (nonnegative ..) _)
         dsimp [C]; omega
       _ = C*(height s t*height (i*u+j*v) (l*u+m*v))^3 := by ring
       _ ≤ C*(T*(G*D*height x y))^3 := by
         gcongr; exact mul_nonneg sp.le (nonnegative ..)
       _ = _ := by ring

#print axioms content_height
#print axioms cubic_contraction
end ThreeCubesResearch.CubicGapExceptionalHeight

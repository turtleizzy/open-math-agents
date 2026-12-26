import Dec26GridQuadratic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Weighted bounds for the cubic and quadratic norms in integral coordinates. -/
namespace ThreeCubesResearch.NormGrid
open EisensteinResidual QuadraticAlgebra

def size (a : Eis) := max |a.re| |a.im|

theorem size_nonneg (a : Eis) : 0 ≤ size a := le_sup_of_le_left (abs_nonneg _)

theorem polar_le (a b : Eis) : |polar a b| ≤ 6*size a*size b := by
  have aux (x y : ℤ) (hx : |x| ≤ size a) (hy : |y| ≤ size b) :
      |x*y| ≤ size a * size b := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (size_nonneg _)
  have hr : |a.re| ≤ size a := le_max_left _ _
  have hi : |a.im| ≤ size a := le_max_right _ _
  have kr : |b.re| ≤ size b := le_max_left _ _
  have ki : |b.im| ≤ size b := le_max_right _ _
  have h1 := abs_le.mp (aux _ _ hr kr)
  have h2 := abs_le.mp (aux _ _ hr ki)
  have h3 := abs_le.mp (aux _ _ hi kr)
  have h4 := abs_le.mp (aux _ _ hi ki)
  rw [polar,abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]

theorem size_norm (a : Eis) : |a.norm| ≤ 3*size a^2 := by
  have h := polar_le a a
  rw [show polar a a = 2*a.norm by rw [norm_formula,polar];ring,abs_mul,
    abs_of_pos (by decide : (0:ℤ)<2)] at h
  linarith only [h]

structure Small (B : Vec Eis) (s T : ℤ) : Prop where
  first : size B.r ≤ 2*s*T
  second : size B.s ≤ T
  third : s*size B.t ≤ T

structure Box (P : Vec ℤ) (s V : ℤ) : Prop where
  first : |P.r| ≤ V
  second : s*|P.s| ≤ V
  third : s^2*|P.t| ≤ V

theorem R_box {n s T : ℤ} {B : Vec Eis}
    (hs : 1 ≤ s) (hn : |n| ≤ s^3) (ht : 0 < T) (h : Small B s T) :
    Box (R n B) s (18*s^2*T^2) := by
  have hp : 0 < s := by omega
  have h0 := size_nonneg B.r
  have h1 := size_nonneg B.s
  have h2 := size_nonneg B.t
  constructor
  · change |B.r.norm + n*polar B.s B.t| ≤ _
    calc
      _ ≤ |B.r.norm| + |n| * |polar B.s B.t| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 3*size B.r^2 + s^3*(6*size B.s*size B.t) :=
        add_le_add (size_norm _) (mul_le_mul hn (polar_le _ _) (abs_nonneg _) (by positivity))
      _ = 3*size B.r^2 + 6*s^2*size B.s*(s*size B.t) := by ring
      _ ≤ 3*(2*s*T)^2 + 6*s^2*T*T := by gcongr <;> first | exact h.first | exact h.second | exact h.third
      _ = _ := by ring
  · change s*|polar B.r B.s + n*B.t.norm| ≤ _
    calc
      _ ≤ s*(|polar B.r B.s| + |n| * |B.t.norm|) := by
        rw [← abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hp.le
      _ ≤ s*(6*size B.r*size B.s+s^3*(3*size B.t^2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (polar_le _ _)
          (mul_le_mul hn (size_norm _) (abs_nonneg _) (by positivity))) hp.le
      _ = s*(6*size B.r*size B.s)+3*s^2*(s*size B.t)^2 := by ring
      _ ≤ s*(6*(2*s*T)*T)+3*s^2*T^2 := by
        gcongr <;> first | exact h.first | exact h.second | exact h.third
      _ ≤ _ := by nlinarith only [show 0 ≤ s^2*T^2 by positivity]
  · change s^2*|polar B.r B.t + B.s.norm| ≤ _
    calc
      _ ≤ s^2*(|polar B.r B.t| + |B.s.norm|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)
      _ ≤ s^2*(6*size B.r*size B.t+3*size B.s^2) :=
        mul_le_mul_of_nonneg_left (add_le_add (polar_le _ _) (size_norm _)) (sq_nonneg _)
      _ = 6*s*size B.r*(s*size B.t)+3*s^2*size B.s^2 := by ring
      _ ≤ 6*s*(2*s*T)*T+3*s^2*T^2 := by
        gcongr <;> first | exact h.first | exact h.second | exact h.third
      _ ≤ _ := by nlinarith only [show 0 ≤ s^2*T^2 by positivity]

theorem Box.bound {n s V : ℤ} {P : Vec ℤ} (h : Box P s V)
    (hs : 1 ≤ s) (hn : |n| ≤ s^3) : |N n P| ≤ 6*V^3 := by
  have hp : 0 < s := by omega
  have hv := (abs_nonneg _).trans h.first
  calc
    _ ≤ |P.r^3| + |n*P.s^3| + |n^2*P.t^3| + |3*n*P.r*P.s*P.t| := by
      unfold N
      exact (abs_sub _ _).trans (add_le_add (le_trans (abs_add_le _ _)
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ |P.r|^3 + s^3*|P.s|^3 + (s^3)^2*|P.t|^3 + 3*s^3*|P.r| * |P.s| * |P.t| := by
      simp only [abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ)<3)]
      gcongr
    _ = |P.r|^3+(s*|P.s|)^3+(s^2*|P.t|)^3+3*|P.r| * (s*|P.s|)*(s^2*|P.t|) := by ring
    _ ≤ V^3+V^3+V^3+3*V*V*V := by
      gcongr <;> first | exact h.first | exact h.second | exact h.third
    _ = _ := by ring

#print axioms Box.bound
#print axioms R_box
end ThreeCubesResearch.NormGrid

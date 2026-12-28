import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Arithmetic of the moving row with a cubic polynomial square divisor.
The local choice of parameters is given separately in the paper proof.
-/

namespace ThreeCubesResearch.Dec27GE.HighSquare

theorem lift_dvd (T n : ℤ) :
    (T^3-n)^3 ∣ (T*(14*n^2-7*n*T^3+2*T^6))^3 - n*(9*n^2)^3 := by
  refine ⟨729*n^4 - 557*n^3*T^3 + 258*n^2*T^6 - 60*n*T^9 + 8*T^12, ?_⟩
  ring

def b (T n : ℚ) := T^3-n
def f (T n : ℚ) := T*(14*n^2-7*n*T^3+2*T^6)/(9*n^2)
def F (T n : ℚ) :=
  (729*n^4 - 557*n^3*T^3 + 258*n^2*T^6 - 60*n*T^9 + 8*T^12)/(9*n^2)^3

def H (T n l : ℚ) := l*b T n-T/n
def A (T n l : ℚ) := n*l + T*(2*T^3-5*n)/(9*n^2)
def G (T n l : ℚ) := f T n + n*H T n l
def U (T n l : ℚ) := G T n l^3 - n
def z (T n l : ℚ) := G T n l + H T n l*U T n l
def d (T n l c : ℚ) := c*b T n*U T n l
def C (T n l : ℚ) :=
  (A T n l^3*(1+n*H T n l^2*(z T n l+G T n l+f T n))-F T n)/n
def K (T n l c : ℚ) := (-4*C T n l/c-c^2*U T n l^2)/3

theorem lift (T n : ℚ) (hn : n ≠ 0) : f T n^3-n = b T n^3*F T n := by
  unfold f b F
  field_simp
  ring

theorem factor_G (T n l : ℚ) (hn : n ≠ 0) : G T n l = b T n*A T n l := by
  unfold G f A H b
  field_simp
  ring

theorem compose (u h n : ℚ) :
    n*((u+h*(u^3-n))^3-n) = (u^3-n) *
      (u^3*(1+n*h^2*((u+h*(u^3-n))+u+(u-n*h)))-((u-n*h)^3-n)) := by
  ring

theorem lift_z (T n l : ℚ) (hn : n ≠ 0) :
    z T n l^3-n = b T n^3 * U T n l * C T n l := by
  have hg : G T n l - n*H T n l = f T n := by unfold G; ring
  have h := compose (G T n l) (H T n l) n
  change n*(z T n l^3-n) = U T n l *
    (G T n l^3*(1+n*H T n l^2*(z T n l+G T n l+(G T n l-n*H T n l)))
    - ((G T n l-n*H T n l)^3-n)) at h
  rw [hg, lift T n hn, factor_G T n l hn] at h
  unfold C
  rw [factor_G T n l hn]
  field_simp
  linear_combination h

theorem row (T n l c : ℚ) (hn : n ≠ 0) (hc : c ≠ 0) :
    4*n = 4*z T n l^3 + d T n l c^3 + 3*d T n l c*b T n^2*K T n l c := by
  have h := lift_z T n l hn
  unfold d K
  have he : c*(C T n l/c) = C T n l := mul_div_cancel₀ _ hc
  linear_combination -4*h + 4*b T n^3*U T n l*he

theorem local_shift (e h n z₀ : ℚ) (hh : h*(e^3-n) = z₀-e) :
    let g := e+n*h
    g+h*(g^3-n)-z₀ = n*h*(1+h*(g^2+g*e+e^2)) := by
  dsimp
  linear_combination hh

theorem square_return (d z r w n : ℤ) (h : 4*n = 4*z^3+d^3+3*d*r^2*w^2)
    (hpar : 2 ∣ d-r*w) : ∃ x y : ℤ, x^3+y^3+z^3=n := by
  obtain ⟨y, hy⟩ := hpar
  have hdy : d = r*w + 2*y := by linear_combination hy
  rw [hdy] at h
  refine ⟨r*w+y,y,?_⟩
  apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
  linear_combination -h

#print axioms lift_dvd
#print axioms lift
#print axioms factor_G
#print axioms compose
#print axioms lift_z
#print axioms row
#print axioms local_shift
#print axioms square_return

end ThreeCubesResearch.Dec27GE.HighSquare

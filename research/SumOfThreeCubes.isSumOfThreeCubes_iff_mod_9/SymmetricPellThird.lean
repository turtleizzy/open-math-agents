import Mathlib.NumberTheory.Pell
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Tactic

/-! A rational repeated-coordinate seed with third coordinate 1/d yields
unbounded integer third coordinates along a conic. The rational companions
are explicit and the original target needs no known integer representation. -/

namespace ThreeCubesResearch.SymmetricPellThird

def level (a : ℤ) := 2*a^3+1
def disc (a : ℤ) := 3*(4*a^6-1)
def scale (a : ℤ) := 4*a^3*(a^3+1)
def third (a t : ℤ) := level a*(1+3*scale a*t^2)
def denom (a t : ℤ) := 6*a^2*t
def left (a l t : ℤ) := 3*t*(level a-third a t)+(third a t-1)*l
def right (a l t : ℤ) := 3*t*(level a-third a t)-(third a t-1)*l

/-- The Pell norm supplies the square difference in the tangent plane. -/
theorem identity {a l t : ℤ} (unit : l^2-disc a*t^2=1) :
    (left a l t)^3+(right a l t)^3+(denom a t*third a t)^3=level a*(denom a t)^3 := by
  simp only [left,right,denom,third,level,scale,disc] at *
  linear_combination -864*t^3*a^9*(a^3+1)*(2*a^3+1)*(12*t^2*a^6+18*t^2*a^3+6*t^2+1)^2*unit

/-- Fermat's theorem for exponent three shows that the tangent discriminant
is never a square up to rational scaling when the two absolute coordinates differ. -/
theorem nonsquare {a b m : ℤ} (an : a≠0) (bn : b≠0) (mn : m≠0) (ab : a^2≠b^2) :
    ¬IsSquare (3*(4*a^6-b^6)*m^2) := by
  rintro ⟨w,hw⟩
  have ff : (3*m*b^3+w)^3+(3*m*b^3-w)^3=(6*m*b*a^2)^3 := by
    linear_combination -18*m*b^3*hw
  have wn : 6*m*b*a^2≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) mn) bn) (pow_ne_zero _ an)
  have zero : 3*m*b^3+w=0 ∨ 3*m*b^3-w=0 := by
    by_contra! no
    exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) _ _ _ no.1 no.2 wn ff
  have sq : w^2=9*m^2*b^6 := by
    rcases zero with h|h
    · linear_combination (w-3*m*b^3)*h
    · linear_combination -(w+3*m*b^3)*h
  apply ab
  apply Odd.pow_injective (show Odd 3 by decide)
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (12:ℤ)≠0) (pow_ne_zero 2 mn))
  linear_combination hw+sq

/-- A nontrivial integer solution with t above any prescribed bound. A scaled
Pell discriminant forces arbitrarily large y in the original equation. -/
theorem unbounded_units {a : ℤ} (ap : 1<a) (B : ℤ) :
    ∃ l t : ℤ, 0<t ∧ B<t ∧ l^2-disc a*t^2=1 := by
  let m := 2*|B|+1
  have mp : 0<m := by dsimp [m]; have := abs_nonneg B;omega
  have apos : 1≤a := by omega
  have apos6 : 1≤a^6 := one_le_pow₀ apos
  have dp : 0<disc a := by dsimp [disc];omega
  have ap0 : a≠0 := by omega
  have ab : a^2≠(1:ℤ)^2 := by nlinarith [mul_pos (show 0<a-1 by omega) (show 0<a+1 by omega)]
  have ns : ¬IsSquare (disc a*m^2) := by
    simpa [disc] using nonsquare ap0 (by decide : (1:ℤ)≠0) mp.ne' ab
  obtain ⟨u,_,uy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (mul_pos dp (sq_pos_of_pos mp)) ns
  have h := u.prop
  refine ⟨u.x,m*u.y,mul_pos mp uy,?_,by linear_combination h⟩
  have le : m≤m*u.y := by
    simpa using mul_le_mul_of_nonneg_left (show 1≤u.y by omega) mp.le
  dsimp [m] at le ⊢
  have := le_abs_self B
  omega

/-- On the displayed Pell orbit, integral companions after scaling require
t to divide the fixed nonzero integer 2a³. -/
theorem integral_divisor {a l t d x y : ℤ} (unit : l^2-disc a*t^2=1)
    (hx : left a l t=denom a t*d*x) (hy : right a l t=denom a t*d*y) :
    t∣2*a^3 := by
  have cop : IsCoprime t l := ⟨-disc a*t,l,by linear_combination unit⟩
  have e : (third a t-1)*l=3*a^2*t*d*(x-y) := by
    simp only [left,right,denom] at hx hy
    linarith only [show 2*((third a t-1)*l-3*a^2*t*d*(x-y))=0 by linear_combination hx-hy]
  obtain ⟨k,hk⟩ := cop.dvd_of_dvd_mul_right
    (show t∣(third a t-1)*l from ⟨3*a^2*d*(x-y),by linear_combination e⟩)
  refine ⟨k-3*(level a)*(scale a)*t,?_⟩
  simp only [third,level] at hk ⊢
  linear_combination hk

/-- An integral third coordinate of arbitrarily large size for fixed n,
even when all three coordinates in the repeated-coordinate seed are fractional. -/
theorem unbounded_thirds {a d n : ℤ} (ap : 1<a) (dp : 0<d)
    (seed : level a=n*d^3) (B : ℤ) :
    ∃ (z : ℤ) (x y : ℚ), B<z ∧ x^3+y^3+(z:ℚ)^3=n ∧
      ¬∃ u v : ℤ, x=u ∧ y=v := by
  have ap0 : 0<a := by omega
  have lev : 0<level a := by dsimp [level];positivity
  have npos : 0<n := pos_of_mul_pos_left (seed ▸ lev) (by positivity : 0≤d^3)
  have sn : 0<scale a := by dsimp [scale];positivity
  obtain ⟨l,t,tp,bt,unit⟩ := unbounded_units ap (max B (2*a^3))
  let z := n*d^2*(1+3*scale a*t^2)
  have scaleZ : third a t=d*z := by unfold third z;rw [seed];ring
  have zbig : B<z := by
    have t2 : t≤t^2 := by nlinarith [mul_nonneg tp.le (show 0≤t-1 by omega)]
    have one : 1≤3*scale a := by omega
    have large := mul_le_mul_of_nonneg_right one (sq_nonneg t)
    have nd : 0<n*d^2 := by positivity
    have final := mul_le_mul_of_nonneg_right (show 1≤n*d^2 by omega)
      (show 0≤1+3*scale a*t^2 by positivity)
    dsimp [z];nlinarith [le_max_left B (2*a^3)]
  let D := denom a t*d
  have dd : D≠0 := by dsimp [D,denom];positivity
  have dq : (D:ℚ)≠0 := by exact_mod_cast dd
  refine ⟨z,(left a l t:ℚ)/D,(right a l t:ℚ)/D,zbig,?_,?_⟩
  · have eq : (left a l t)^3+(right a l t)^3+(D*z)^3=n*D^3 := by
      have e := identity unit
      rw [seed,scaleZ] at e
      dsimp [D];linear_combination e
    field_simp
    exact_mod_cast (show (left a l t)^3+(right a l t)^3+D^3*z^3=D^3*n by linear_combination eq)
  · rintro ⟨u,v,hu,hv⟩
    have e1 : left a l t=denom a t*d*u := by
      change left a l t=D*u
      exact_mod_cast ((div_eq_iff dq).1 hu).trans (mul_comm _ _)
    have e2 : right a l t=denom a t*d*v := by
      change right a l t=D*v
      exact_mod_cast ((div_eq_iff dq).1 hv).trans (mul_comm _ _)
    have hle := Int.le_of_dvd (show 0<2*a^3 by positivity) (integral_divisor unit e1 e2)
    omega

/-- All three coordinates of the seed (a/5,a/5,1/5) are nonintegral.
The resulting target is a fixed integer for every nonnegative k. -/
theorem denominator_five (k : ℕ) (B : ℤ) :
    let a := 158+250*(k:ℤ)
    let n := 250000*(k:ℤ)^3+474000*(k:ℤ)^2+299568*(k:ℤ)+63109
    ¬(5:ℤ)∣a ∧ 2*a^3+1=125*n ∧
      ∃ (z : ℤ) (x y : ℚ), B<z ∧ x^3+y^3+(z:ℚ)^3=n ∧
        ¬∃ u v : ℤ, x=u ∧ y=v := by
  dsimp only
  refine ⟨by omega,by ring,?_⟩
  apply unbounded_thirds (a:=158+250*(k:ℤ)) (d:=5) (by omega) (by decide)
  unfold level;ring

/-- A split prime denominator for the same construction. The three
numerators of the source are p-adic units. -/
theorem denominator_thirty_one (k : ℕ) (B : ℤ) :
    let a := 21748+59582*(k:ℤ)
    let n := 14200058896*(k:ℤ)^3+15549472032*(k:ℤ)^2+5675706048*(k:ℤ)+690562335
    ¬(31:ℤ)∣a ∧ 2*a^3+1=31^3*n ∧
      ∃ (z : ℤ) (x y : ℚ), B<z ∧ x^3+y^3+(z:ℚ)^3=n ∧
        ¬∃ u v : ℤ, x=u ∧ y=v := by
  dsimp only
  refine ⟨by omega,by ring,?_⟩
  apply unbounded_thirds (a:=21748+59582*(k:ℤ)) (d:=31) (by omega) (by decide)
  unfold level;ring

end ThreeCubesResearch.SymmetricPellThird

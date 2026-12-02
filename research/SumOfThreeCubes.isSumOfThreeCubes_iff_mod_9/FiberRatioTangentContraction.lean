import CubicPath
import Mathlib.Tactic

/-! A rational tangent operation multiplying the first two affine coordinates
by a fixed scalar on every fiber of the third coordinate. -/
namespace ThreeCubesResearch.FiberRatioTangentContraction

open CubicPath

def move {R : Type*} [CommRing R] (n a b c d : R) : Point R :=
  ![a*(n*d^3+c^3),b*(n*d^3+c^3),-c*(2*n*d^3-c^3),d*(n*d^3-2*c^3)]

theorem move_on {R : Type*} [CommRing R] {n a b c d : R}
    (h : a^3+b^3+c^3=n*d^3) : On n (move n a b c d) := by
  dsimp [On,move]
  linear_combination (n*d^3+c^3)^3*h

theorem move_tangent {R : Type*} [CommRing R] {n a b c d : R}
    (h : a^3+b^3+c^3=n*d^3) : mix n ![a,b,c,d] (move n a b c d)=0 := by
  dsimp [mix,move]
  linear_combination (n*d^3+c^3)*h

def multiplier {K : Type*} [Field K] (n c : K) := (n+c^3)/(n-2*c^3)
def next {K : Type*} [Field K] (n c : K) := -c*(2*n-c^3)/(n-2*c^3)

theorem affine_step {K : Type*} [Field K] {n x y c : K} (h : x^3+y^3+c^3=n)
    (unit : n-2*c^3≠0) :
    let k := multiplier n c
    let z := next n c
    (k*x)^3+(k*y)^3+z^3=n ∧ x^2*(k*x)+y^2*(k*y)+c^2*z=n := by
  dsimp only [multiplier,next]
  set f := n-2*c^3 with ef
  have hf : f≠0 := unit
  constructor <;> field_simp [hf] <;> rw [ef]
  · linear_combination (n+c^3)^3*h
  · linear_combination (n+c^3)*h

/-- Three rational coordinates have exact common denominator d if precisely its
integer multiples clear them. This also expresses exactness when d is signed. -/
def Exact (x y z : ℚ) (d : ℤ) : Prop :=
  ∀ i : ℤ, (∃ A B C : ℤ, i*x=A ∧ i*y=B ∧ i*z=C) ↔ d∣i

private theorem clears {a d i : ℤ} (hd : d≠0) :
    (∃ A : ℤ, (i:ℚ)*((a:ℚ)/d)=A) ↔ d∣i*a := by
  have hq : (d:ℚ)≠0 := by exact_mod_cast hd
  constructor
  · rintro ⟨A,h⟩
    refine ⟨A,?_⟩
    rw [←mul_div_assoc,div_eq_iff hq] at h
    exact_mod_cast (by simpa [mul_comm] using h : (i:ℚ)*a=d*A)
  · rintro ⟨A,h⟩
    refine ⟨A,?_⟩
    rw [←mul_div_assoc,div_eq_iff hq]
    exact_mod_cast (by simpa [mul_comm] using h : i*a=A*d)

theorem exact_of_primitive {a b d u v : ℤ} (hd : d≠0) (hv : v≠0) (vd : v∣d)
    (cop : IsCoprime ((a.gcd b):ℤ) d) :
    Exact ((a:ℚ)/d) ((b:ℚ)/d) ((u:ℚ)/v) d := by
  intro i
  constructor
  · rintro ⟨A,B,_,ha,hb,_⟩
    have da := (clears hd).mp ⟨A,ha⟩
    have db := (clears hd).mp ⟨B,hb⟩
    have dg : d∣i*((a.gcd b):ℤ) := by
      rw [Int.gcd_eq_gcd_ab]
      ring_nf
      obtain ⟨j,hj⟩ := da
      obtain ⟨k,hk⟩ := db
      exact ⟨j*a.gcdA b+k*a.gcdB b,by linear_combination a.gcdA b*hj+a.gcdB b*hk⟩
    exact cop.symm.dvd_of_dvd_mul_right dg
  · intro h
    obtain ⟨A,ha⟩ := (clears hd).mpr (dvd_mul_of_dvd_left h a)
    obtain ⟨B,hb⟩ := (clears hd).mpr (dvd_mul_of_dvd_left h b)
    obtain ⟨C,hc⟩ := (clears hv).mpr (dvd_mul_of_dvd_left (vd.trans h) u)
    exact ⟨A,B,C,ha,hb,hc⟩

/-- When the denominator of the elliptic pair is sufficiently divisible, scalar
multiplication of its two affine coordinates gives the exact global denominator
change with no exceptional places left. The old pair denominator is s*D and the
new one is t*D for the scale s/t. -/
theorem exact_step {a b s t D u v u' v' : ℤ} (hs : s≠0) (ht : t≠0) (hD : D≠0)
    (hv : v≠0) (hv' : v'≠0) (vold : v∣s*D) (vnew : v'∣t*D)
    (told : t∣s*D) (cop : IsCoprime ((a.gcd b):ℤ) (s*D)) :
    let x : ℚ := (a:ℚ)/(s*D)
    let y : ℚ := (b:ℚ)/(s*D)
    let k : ℚ := (s:ℚ)/t
    Exact x y ((u:ℚ)/v) (s*D) ∧ Exact (k*x) (k*y) ((u':ℚ)/v') (t*D) := by
  have reduce (t : ℤ) (h : t∣s*D) : IsCoprime ((a.gcd b):ℤ) t := by
    obtain ⟨j,l,be⟩ := cop
    obtain ⟨m,em⟩ := h
    exact ⟨j,l*m,by linear_combination be-l*em⟩
  have cs := reduce t told
  have cd := reduce D (dvd_mul_left D s)
  have cx (a : ℤ) : ((s:ℚ)/t)*((a:ℚ)/(s*D))=(a:ℚ)/(t*D) := by
    have st : (s:ℚ)≠0 := by exact_mod_cast hs
    field_simp
  dsimp only
  rw [cx,cx]
  constructor
  · simpa using (exact_of_primitive (a:=a) (b:=b) (u:=u) (mul_ne_zero hs hD) hv vold cop)
  · simpa using (exact_of_primitive (a:=a) (b:=b) (u:=u') (mul_ne_zero ht hD) hv' vnew
      (cs.mul_right cd))

theorem boundary_fixed {R : Type*} [CommRing R] (n a b c : R) :
    move n a b c 0=scale (c^3) ![a,b,c,0] := by
  funext i; fin_cases i <;> simp [move,scale] <;> ring

/-- An integer value of the new distinguished coordinate forces the old one
to be integral, before any of the other two coordinates are considered. -/
theorem last_requires_integral {n r e z : ℤ} (cop : IsCoprime r e)
    (eqn : e*(n*e^3-2*r^3)*z = -r*(2*n*e^3-r^3)) :
    IsUnit e ∧ (n*e^3-2*r^3)∣r*(2*n*e^3-r^3) := by
  have both : e∣r*(2*n*e^3-r^3) := ⟨-((n*e^3-2*r^3)*z),by linear_combination eqn⟩
  obtain ⟨j,hj⟩ := cop.symm.dvd_of_dvd_mul_left both
  have root : e∣r^3 := ⟨2*n*e^2-j,by linear_combination -hj⟩
  exact ⟨(cop.pow_left (m:=3)).symm.isUnit_of_dvd root,
    ⟨-e*z,by linear_combination eqn⟩⟩

/-- At a distinguished coordinate coprime to n, landing integrally requires
the Thue value n−2c³ to divide three. -/
theorem last_thue {n c z : ℤ} (nc : IsCoprime n c)
    (eqn : (n-2*c^3)*z = -c*(2*n-c^3)) : (n-2*c^3)∣3 := by
  obtain ⟨a,b,be⟩ := nc
  have fc : IsCoprime (n-2*c^3) c := ⟨a,b+2*a*c^2,by linear_combination be⟩
  have both : (n-2*c^3)∣c*(2*n-c^3) := ⟨-z,by linear_combination eqn⟩
  obtain ⟨j,hj⟩ := fc.dvd_of_dvd_mul_left both
  have cube : (n-2*c^3)∣3*c^3 := ⟨j-2,by linear_combination hj⟩
  exact (fc.pow_right (n:=3)).dvd_of_dvd_mul_right cube

/-- The n=36 contraction has exact positive denominators seven and two. -/
theorem example_thirty_six :
    let x : ℚ := -17/7
    let y : ℚ := 20/7
    let c : ℚ := 3
    x^3+y^3+c^3=36 ∧ multiplier 36 c= -7/2 ∧ next 36 c=15/2 ∧
    multiplier 36 c*x=17/2 ∧ multiplier 36 c*y= -10 ∧
    Exact x y c 7 ∧ Exact (17/2) (-10) (15/2) 2 := by
  dsimp only
  have h₇ := exact_of_primitive (a:=-17) (b:=20) (d:=7) (u:=3) (v:=1)
    (by decide) (by decide) (by decide) (by norm_num [Int.isCoprime_iff_gcd_eq_one])
  have h₂ := exact_of_primitive (a:=17) (b:=-20) (d:=2) (u:=15) (v:=2)
    (by decide) (by decide) (by decide) (by norm_num [Int.isCoprime_iff_gcd_eq_one])
  norm_num [multiplier,next] at h₇ h₂ ⊢
  exact ⟨h₇,h₂⟩

#print axioms last_requires_integral
#print axioms last_thue
#print axioms example_thirty_six
#print axioms move_on
#print axioms move_tangent
#print axioms affine_step
#print axioms exact_step
#print axioms boundary_fixed
end ThreeCubesResearch.FiberRatioTangentContraction

import CubicPath

/-! An ordered ordinary split-line section of a split-node cubic, a quartic
model of the projection and identities for the coordinate-zero cusp case. -/
namespace ThreeCubesResearch.OrderedParallelNodalSection
variable {K : Type*} [Field K]

def boundary (b c k t : K) := t^3+b*t^2+c*t-k

def r1 (g k t : K) := -t*(g-k)/(k+t^3)
def r2 (g k t : K) := t*(k+t^3)/(g+t^3)
def r3 (g k t : K) := -k*(g+t^3)/(t^2*(g-k))

theorem split_section (b c k t : K) (ht : t ≠ 0)
    (hg : boundary b c k t-k ≠ 0) (hp : boundary b c k t+t^3 ≠ 0)
    (hk : k+t^3 ≠ 0) :
    let g := boundary b c k t
    let a := r1 g k t
    let x := r2 g k t
    let y := r3 g k t
    a*x*y = k ∧ a*x+x*y+y*a = t*(a+x+y+b)+c := by
  dsimp only [r1,r2,r3]
  constructor
  · field_simp
  · field_simp
    unfold boundary
    ring

theorem split_line (b c k t a x y z : K) (p : a*x*y=k)
    (s : a*x+x*y+y*a=t*(a+x+y+b)+c) :
    (z-a)*(z-x)*(z-y) = boundary b c k z-(a+x+y+b)*z*(z-t) := by
  unfold boundary
  linear_combination z*s - p

theorem quartic (t h k z x y : K) (hp : z*x*y=k)
    (hs : z*x+x*y+y*z=t*(z+x+y)+h) :
    (z*(z-t)*(x-y))^2 = (t*z^2+h*z-k)^2-4*k*z*(z-t)^2 := by
  have loc : z*(z-t)*(x+y) = t*z^2+h*z-k := by
    linear_combination z*hs-hp
  calc
    _ = (z*(z-t)*(x+y))^2-4*(z*x*y)*z*(z-t)^2 := by ring
    _ = _ := by rw [loc,hp]

theorem cusp_tate (t f u v : K) (h : u*v*(3*t-u-v)=f) :
    (u*v^2)^2 + (3*t)*(-u*v)*(u*v^2) + f*(u*v^2) = (-u*v)^3 := by
  linear_combination -u*v^2*h

theorem cusp_discriminant (t k : K) :
    (t^3-k)^3*((3*t)^3-27*(t^3-k))=27*k*(t^3-k)^3 := by ring

theorem split_center_family (b y : ℚ) (hb : b ≠ 0) (h : 1296*y^2 = b*(216*b^3+215)) :
    (7740*y/b^2)^2 = (215/b)^3+9984600 := by
  field_simp
  linear_combination 46225*h

theorem infinite_order_check :
    (9460:ℤ)^2=430^3+9984600 ∧
    ((3:ℚ)*430^2/(2*9460))^2-2*430= -215/484 := by norm_num

theorem example_242 :
    (6:ℤ)^3+3^3+(-1)^3=242 ∧ -(242:ℤ)*6*3*(-1)=66^2 ∧
    (1:ℤ)^3+0^3+(-36)^3= -46655 ∧ (0:ℤ)^3+1^3+(-9)^3= -728 ∧
    (1:ℤ)^3+1^3+(-45)^3 = -91123 ∧
    Nat.gcd (Int.gcd 46655 728) 91123=1 := by decide +kernel

/-- Reducedness of the numerators (a, e*b, e*c) over the common
denominator e*J, after sending the line direction to the first axis. -/
theorem line_denominator (a e b c J : ℕ) (root : a.Coprime e)
    (transverse : (b.gcd c).Coprime J) :
    (a.gcd ((e*b).gcd (e*c))).Coprime (e*J) := by
  let d := a.gcd ((e*b).gcd (e*c))
  have hd : d ∣ a := Nat.gcd_dvd_left ..
  have he : d.Coprime e := root.coprime_dvd_left hd
  have hg : d ∣ e*(b.gcd c) := by
    simpa [d,Nat.gcd_mul_left] using (Nat.gcd_dvd_right a ((e*b).gcd (e*c)))
  exact he.mul_right (transverse.coprime_dvd_left (he.dvd_of_dvd_mul_left hg))

theorem prime_distribution (q e₁ e₂ e₃ content : ℕ) (hq : 0 < q)
    (prod : content*e₁*e₂*e₃=q) (third : q ∣ e₃) :
    e₁=1 ∧ e₂=1 ∧ e₃=q := by
  have other : e₃ ∣ q := prod ▸ dvd_mul_left ..
  have eq3 := Nat.dvd_antisymm other third
  rw [eq3] at prod
  have h1 : content*e₁*e₂=1 :=
    Nat.eq_of_mul_eq_mul_right hq (by simpa using prod)
  have hab : content*e₁=1 := Nat.eq_one_of_mul_eq_one_right h1
  refine ⟨?_,?_,eq3⟩
  · exact Nat.eq_one_of_mul_eq_one_left hab
  · exact Nat.eq_one_of_mul_eq_one_left h1

theorem direction_cube_sum {R : Type*} [CommRing R] (n d q a b c x y z : R)
    (source : a^3+b^3+c^3=n*d^3) (companion : x^3+y^3+z^3=n*q^3) :
    (d*x-q*a)^3+(d*y-q*b)^3+(d*z-q*c)^3 =
      -3*d*q*(d*(x^2*a+y^2*b+z^2*c)-q*(a^2*x+b^2*y+c^2*z)) := by
  linear_combination d^3*companion-q^3*source

def points242 : Fin 3 → CubicPath.Point ℤ :=
  ![![101896880588687278811670,31071586229910622941483,-41179080174906361180729,
      16143607012756327613689],
    ![98641413672446519495574,37582520062392141573675,17419324317427306508999,
      16143607012756327613689],
    ![574637040827790820872089892,222104681855556527573821713,
      125654559590697359032245653,94262521347484196936330071]]

theorem exact_242 :
    Nat.Prime 5839 ∧ (1:ℤ)^3+(-2)^3+(-18)^3 = -5839 ∧
    (∀ i, CubicPath.On 242 (points242 i) ∧
      Nat.gcd (Int.gcd (points242 i 0) (points242 i 1))
        (Int.gcd (points242 i 2) (points242 i 3)) = 1 ∧
      36*points242 i 0+9*points242 i 1+points242 i 2 = 242*points242 i 3) ∧
    (∀ i, let dx := points242 i 0*points242 0 3-points242 0 0*points242 i 3
          points242 i 1*points242 0 3-points242 0 1*points242 i 3 = -2*dx ∧
          points242 i 2*points242 0 3-points242 0 2*points242 i 3 = -18*dx) ∧
    points242 0 3=points242 1 3 ∧ points242 2 3=5839*points242 0 3 := by
  constructor
  · norm_num1
  · unfold CubicPath.On
    decide +kernel

#print axioms split_section
#print axioms split_line
#print axioms quartic
#print axioms cusp_tate
#print axioms cusp_discriminant
#print axioms example_242
#print axioms exact_242
#print axioms split_center_family
#print axioms infinite_order_check
#print axioms line_denominator
#print axioms prime_distribution
#print axioms direction_cube_sum
end ThreeCubesResearch.OrderedParallelNodalSection

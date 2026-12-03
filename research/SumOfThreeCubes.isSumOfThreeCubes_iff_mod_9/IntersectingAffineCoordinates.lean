import Mathlib

/-! Three rational pairs with the same integral third coordinate. -/
namespace ThreeCubesResearch.IntersectingAffineCoordinates

def normForm {R : Type*} [CommRing R] (e k : R) := e^2+e*k+k^2
def firstNum {R : Type*} [CommRing R] (e k : R) := 3*e*k*(e+k)
def secondNum {R : Type*} [CommRing R] (e k : R) := (e-k)*normForm e k+3*k*e^2
def h {R : Type*} [CommRing R] (a b : R) := a^2+a*b+b^2
def product {R : Type*} [CommRing R] (a b : R) := a*b*(a+b)
def level {R : Type*} [CommRing R] (a b : R) := -9*(product a b)^2
def fiber {R : Type*} [CommRing R] (a b : R) := level a b+(h a b)^3
def quartic {R : Type*} [CommRing R] (a b : R) := a^4+2*a^3*b-a*b^3+b^4

theorem pair_identity {R : Type*} [CommRing R] (e k : R) :
    (firstNum e k)^3+(secondNum e k)^3=
      (9*e^2*k-(k-e)^3)*(normForm e k)^3 := by
  unfold firstNum secondNum normForm
  ring

theorem three_scales {R : Type*} [CommRing R] (a b : R) :
    let c := -(a+b)
    let hit := fun (e k : R) => 9*e^2*k=level a b ∧ k-e= -h a b
    hit (-a*b) (-c^2) ∧ hit (-b*c) (-a^2) ∧ hit (-c*a) (-b^2) := by
  dsimp [level,product,h]
  repeat' apply And.intro
  all_goals ring

theorem split_twist {R : Type*} [CommRing R] (a b : R) :
    fiber a b=(a^3-3*a*b^2-b^3)*(a^3+3*a^2*b-b^3) := by
  unfold fiber level product h
  ring

theorem marked_line {R : Type*} [CommRing R] (a b : R) :
    let c := -(a+b)
    let onLine := fun (e k : R) =>
      let X := 12*normForm e k
      let Y := 36*(firstNum e k-secondNum e k)
      Y^2=X^3-432*(fiber a b)^2 ∧
      Y= -6*h a b*X+36*((h a b)^3-3*(product a b)^2)
    onLine (-a*b) (-c^2) ∧ onLine (-b*c) (-a^2) ∧ onLine (-c*a) (-b^2) := by
  dsimp [normForm,firstNum,secondNum,fiber,level,h,product]
  repeat' apply And.intro
  all_goals ring

theorem formulas_cycle {R : Type*} [CommRing R] (a b : R) :
    let c := -(a+b)
    normForm (-c*a) (-b^2)=quartic a b ∧ normForm (-b*c) (-a^2)=quartic b a ∧
    quartic c b=quartic a b ∧ quartic c a=quartic b a ∧
    normForm (-a*b) (-c^2)=quartic b c := by
  dsimp [normForm,quartic]
  repeat' apply And.intro
  all_goals ring

theorem disjoint_roots {K : Type*} [Field K] {a b : K} (p3 : (3:K)≠0)
    (primitive : a≠0 ∨ b≠0) (first : quartic a b=0) : quartic b a≠0 := by
  intro second
  unfold quartic at first second
  have ha : a≠0 := by
    rintro rfl
    simp at first
    exact primitive.elim (fun h => h rfl) (fun h => h first)
  have hb : b≠0 := by
    rintro rfl
    simp at second
    exact ha second
  have eqn : 3*a*b*(a-b)*(a+b)=0 := by linear_combination first-second
  have factors : a-b=0 ∨ a+b=0 := by
    by_contra! ne
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero p3 ha) hb) ne.1) ne.2) eqn
  rcases factors with same|opp
  · obtain rfl := sub_eq_zero.mp same
    exact (mul_ne_zero p3 (pow_ne_zero 4 ha)) (by linear_combination first : 3*a^4=0)
  · have eq : b= -a := by linear_combination opp
    rw [eq] at first
    exact (pow_ne_zero 4 ha) (by linear_combination first : a^4=0)

theorem fiber_901_marks :
    (540:ℚ)^3+361^3=901*61^3 ∧ (-396:ℚ)^3+1297^3=901*133^3 ∧
    (-2736:ℚ)^3+3637^3=901*313^3 ∧ (901:ℤ)+(-13)^3= -1296 := by norm_num

theorem no_integer_pair_901 (x y : ℤ) : x^3+y^3≠901 := by
  intro eq
  let s := x+y
  let w := x-y
  have id : s*(s^2+3*w^2)=3604 := by dsimp [s,w]; linear_combination 4*eq
  have nonneg : 0 ≤ s^2+3*w^2 := by positivity
  have pos : 0<s := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h nonneg
    omega
  have bound : s^3≤3604 := by
    nlinarith [mul_nonneg pos.le (sq_nonneg w)]
  have upper : s≤15 := by
    by_contra! h
    have := pow_le_pow_left₀ (by norm_num : (0:ℤ)≤16) (by omega : 16 ≤ s) 3
    norm_num at this
    omega
  have divisor : s∣901 := ⟨x^2-x*y+y^2, by dsimp [s]; linear_combination -eq⟩
  have one : s=1 := by interval_cases s <;> first | rfl | norm_num at divisor
  rw [one] at id
  have square : w^2=1201 := by linarith
  by_cases small : -34≤w ∧ w≤34
  · nlinarith [mul_nonneg (by omega : 0≤34-w) (by omega : 0≤34+w)]
  · rcases lt_or_ge w (-34) with L|R
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (by omega : w+35≤0) (by omega : w-35≤0)]
    · nlinarith [mul_nonneg (by omega : 0≤w-35) (by omega : 0≤w+35)]

#print axioms disjoint_roots
#print axioms marked_line
#print axioms no_integer_pair_901
end ThreeCubesResearch.IntersectingAffineCoordinates

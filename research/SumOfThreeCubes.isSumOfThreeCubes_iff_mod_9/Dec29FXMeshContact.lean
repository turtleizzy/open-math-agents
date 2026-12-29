import Dec29BlockEliminate

/-! The two contact estimates at a prime dividing the rational denominator.
The multiplier in the independent case is normalized by the primitive normal. -/
namespace ThreeCubesResearch.MeshContact

open Stride XS

variable {p h : ℕ} {D n g k m R : ℤ} {A X W N U v w : Vec} {i j : Fin 3}

def Square (A : Vec) : Vec := fun j => A j ^ 2

theorem polar_as_dot (X A : Vec) : polar X A = dot X (Square A) := rfl

theorem dot_scale (g : ℤ) (x y : Vec) : dot x (g • y) = g * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]
  ring

theorem dot_sub (x y z : Vec) : dot (x-y) z = dot x z - dot y z := by
  simp only [dot,Pi.sub_apply]
  ring

theorem dot_ne (h : dot U N = 1) : N ≠ 0 := by
  intro h0
  simp [h0,dot] at h

theorem cross_nested (a b x : Vec) :
    cross (cross a b) x = dot a x • b - dot b x • a := by
  ext i
  fin_cases i <;> simp [cross,dot] <;> ring

theorem primitive_multiple (un : dot U N = 1) {C : Vec} (par : cross C N = 0) :
    C = dot U C • N := by
  ext j
  rw [Pi.smul_apply,smul_eq_mul]
  calc
    _ = C j * dot U N := by rw [un,mul_one]
    _ = _ := by
      unfold dot
      linear_combination U 0 * (cross_coord par j 0) +
        U 1 * (cross_coord par j 1) + U 2 * (cross_coord par j 2)

theorem cross_normal (un : dot U N = 1) (a : dot v N = 0) (b : dot w N = 0) :
    cross v w = dot U (cross v w) • N := by
  apply primitive_multiple un
  rw [cross_nested,a,b]
  simp

theorem cross_bound (a : ∀ j, |v j| ≤ R) (b : ∀ j, |w j| ≤ R) (i : Fin 3) :
    |cross v w i| ≤ 2 * R ^ 2 := by
  have pos : 0 ≤ R := (abs_nonneg _).trans (a 0)
  have prod (s t : Fin 3) : |v s * w t| ≤ R ^ 2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (a s) (b t) (abs_nonneg _) pos
  have minor (s t : Fin 3) :
      |v s * w t - v t * w s| ≤ 2 * R ^ 2 := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (prod s t) (prod t s))
  fin_cases i
  · exact minor 1 2
  · exact minor 2 0
  · exact minor 0 1

theorem minor_polar (x a b : Vec) (i : Fin 3) :
    cube x * cross a b i - dot x (cross a b) * x i ^ 2 =
      cross x b i * polar a x + cross a x i * polar b x := by
  fin_cases i <;> simp [cube,cross,dot,polar] <;> ring

theorem contact_product (a : m ∣ 3 * polar v X) (b : m ∣ 3 * polar w X)
    (f : m ∣ cube X - n) (e : Square A = g • N)
    (t : polar X A = n * D ^ 2) (c : cross v w = k • N) (i : Fin 3) :
    m ∣ 3 * k * n * (A i ^ 2 - D ^ 2 * X i ^ 2) := by
  have r : m ∣ 3 * (cube X * cross v w i - dot X (cross v w) * X i ^ 2) := by
    rw [minor_polar, mul_add,mul_left_comm 3 (cross X w i),
      mul_left_comm 3 (cross v X i)]
    exact dvd_add (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)
  have p := dvd_sub (dvd_mul_of_dvd_right r g)
    (dvd_mul_of_dvd_right f (3*k*A i^2))
  rw [c,dot_scale,Pi.smul_apply,smul_eq_mul] at p
  rw [polar_as_dot,e,dot_scale] at t
  have u : A i ^ 2 = g * N i := congrFun e i
  have eq : 3*k*n*(A i^2-D^2*X i^2) =
      g*(3*(cube X*(k*N i) - k*dot X N*X i^2)) - 3*k*A i^2*(cube X-n) := by
    linear_combination 3*k*cube X*u + 3*k*X i^2*t
  rw [eq]
  exact p

theorem off_prime (hp : p.Prime) (pd : (p : ℤ) ∣ D) (unit : ¬(p : ℤ) ∣ A i) :
    ¬(p : ℤ) ∣ A i ^ 2 - D ^ 2 * X i ^ 2 := by
  intro bad
  have prim := Nat.prime_iff_prime_int.mp hp
  exact unit (prim.dvd_of_dvd_pow
    ((dvd_sub_left (dvd_mul_of_dvd_left (dvd_pow pd (by decide : (2 : ℕ) ≠ 0)) _)).mp bad))

theorem no_independent
    (hn : n ≠ 0) (hp : p.Prime) (pd : (p : ℤ) ∣ D) (unit : ¬(p : ℤ) ∣ A i)
    (un : dot U N = 1) (e : Square A = g • N)
    (t : polar X A = n * D ^ 2)
    (f : (p : ℤ)^h ∣ cube X - n)
    (a : (p : ℤ)^h ∣ 3 * polar v X) (b : (p : ℤ)^h ∣ 3 * polar w X)
    (dv : dot v N = 0) (dw : dot w N = 0)
    (sv : ∀ j, |v j| ≤ R) (sw : ∀ j, |w j| ≤ R)
    (cap : 6 * |n| * R ^ 2 < (p : ℤ)^h * |N j|) : cross v w = 0 := by
  let k := dot U (cross v w)
  have c : cross v w = k • N := cross_normal un dv dw
  by_contra ne
  have nk : k ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at c
    exact ne c
  have mm := contact_product a b f e t c i
  have pr := Nat.prime_iff_prime_int.mp hp
  have fact := pr.coprime_iff_not_dvd.mpr (off_prime (X := X) hp pd unit)
  have small : (p : ℤ)^h ≤ |3*k*n| := by
    have div : (p : ℤ)^h ∣ 3*k*n := fact.pow_left.dvd_of_dvd_mul_right mm
    exact Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (mul_ne_zero (by decide) nk) hn))
      ((dvd_abs ..).mpr div)
  have bound := cross_bound sv sw j
  rw [c,Pi.smul_apply,smul_eq_mul,abs_mul] at bound
  apply cap.not_ge
  calc
    _ ≤ |3*k*n| * |N j| := mul_le_mul_of_nonneg_right small (abs_nonneg _)
    _ = 3 * |n| * (|k| * |N j|) := by
      rw [abs_mul,abs_mul,abs_of_pos (by decide : (0 : ℤ)<3)]
      ring
    _ ≤ 3 * |n| * (2 * R^2) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring

theorem no_parallel (hn : ¬ Represented n) (nd : D ≠ 0) (hp : p.Prime)
    (pd : (p : ℤ) ∣ D) (unit : ¬(p : ℤ) ∣ A i)
    (valA : cube A = n * D ^ 3) (valX : (p : ℤ)^h ∣ cube X - n)
    (e : W = A - D • X) (t : polar W A = 0)
    (a : (p : ℤ)^h ∣ 3 * polar v X)
    (sv : ∀ j, |v j| ≤ R) (nv : v ≠ 0) (par : cross v W = 0)
    (cap : 3 * R * |Block.coeff A i| < (p : ℤ)^h) : False := by
  obtain ⟨k,nk⟩ := exists_coord nv
  have contact : (p : ℤ)^h ∣ 3 * v k * polar W X := by
    rw [mul_assoc, coord_move par, mul_left_comm]
    exact dvd_mul_of_dvd_right a _
  have mm : (p : ℤ)^h ∣ 3 * v k * Block.coeff A i * W i ^ 5 := by
    rw [← Nat.cast_pow]
    apply Block.eliminate e valA t
    · rw [Nat.cast_pow]
      exact valX
    · rw [Nat.cast_pow]
      exact contact
  have prim := Nat.prime_iff_prime_int.mp hp
  have nu : ¬ (p : ℤ) ∣ W i := by
    rw [e,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact fun bad => unit ((dvd_sub_left (dvd_mul_of_dvd_left pd _)).mp bad)
  have co := prim.coprime_iff_not_dvd.mpr (show ¬ (p : ℤ) ∣ W i ^ 5 from
    fun bad => nu (prim.dvd_of_dvd_pow bad))
  have div : (p : ℤ)^h ∣ 3*v k*Block.coeff A i :=
    co.pow_left.dvd_of_dvd_mul_right mm
  have nz := mul_ne_zero (mul_ne_zero (by decide : (3 : ℤ) ≠ 0) nk)
    (Block.coeff_ne hn nd valA i)
  have le := Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs ..).mpr div)
  rw [abs_mul,abs_mul,abs_of_pos (by decide : (0 : ℤ)<3)] at le
  exact cap.not_ge (le.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sv k) (by decide)) (abs_nonneg _)))

#print axioms cross_normal
#print axioms contact_product
#print axioms no_independent
#print axioms no_parallel

end ThreeCubesResearch.MeshContact

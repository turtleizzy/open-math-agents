import Dec29ICNHit

/-! A matching slope bound for every integral Hesse row, even without primitivity. -/
namespace ThreeCubesResearch.ICN
open Real

def NotCube (d : ℤ) : Prop := ∀ t : ℤ, d ≠ t^3

variable {d h k x y z w n : ℤ}

theorem NotCube.ne (e : NotCube d) : d≠0 := by simpa using e 0

theorem NotCube.shift (ed : NotCube d) (ek : NotCube k) (e : k*h=d) :
    NotCube (h*d^2) := by
  intro a ha
  have eq : d^3=a^3*k := by rw [←ha,←e];ring
  have a0 : a≠0 := by
    intro f
    have g := pow_ne_zero 3 ed.ne
    rw [f] at eq
    exact g (by simpa using eq)
  obtain ⟨u,hu⟩ := (Int.pow_dvd_pow_iff (n:=3) (by decide)).mp (show a^3∣d^3 from ⟨k,eq⟩)
  apply ek u
  apply mul_left_cancel₀ (pow_ne_zero 3 a0)
  rw [←eq,hu,mul_pow]

theorem size_mul (hx : x≠0) (hy : y≠0) : size (x*y)=size x+size y := by
  unfold size
  rw [abs_mul,Int.cast_mul,Real.log_mul]
  · exact_mod_cast (abs_pos.mpr hx).ne'
  exact_mod_cast (abs_pos.mpr hy).ne'

theorem size_mono (hx : x≠0) (h : |x| ≤ |y|) : size x ≤ size y :=
  Real.log_le_log (by exact_mod_cast abs_pos.mpr hx) (by exact_mod_cast h)

theorem size_pow (x : ℤ) (a : ℕ) : size (x^a) = a*size x := by
  unfold size
  rw [abs_pow,Int.cast_pow,Real.log_pow]

theorem size_two : size 2 ≤ 1 := by simpa [size] using log_two

noncomputable def coeff (k d : ℤ) : ℝ := (rho-1)*size d-(rho-2)*size k

theorem coeff_le (ek : NotCube k) (ed : NotCube d) (e : k*h=d) :
    size d≤coeff k d := by
  have h0 : h≠0 := right_ne_zero_of_mul (e ▸ ed.ne : k*h≠0)
  have h1 := size_mul ek.ne h0
  rw [e] at h1
  unfold coeff
  nlinarith [mul_nonneg (show 0≤rho-2 by linarith [rho_bounds.1]) (size_nonneg h0),
    congrArg (fun u => (rho-2)*u) h1]

theorem coeff_move (ek : NotCube k) (ed : NotCube d) (e : k*h=d) :
    coeff d (h*d^2) = rho*coeff k d := by
  have h0 : h≠0 := right_ne_zero_of_mul (e ▸ ed.ne : k*h≠0)
  have eq : k*(h*d^2)=d^3 := by rw [←e]; ring
  have j := congrArg size eq
  rw [size_mul ek.ne (mul_ne_zero h0 (pow_ne_zero 2 ed.ne)),size_pow] at j
  simp only [Nat.cast_ofNat] at j
  unfold coeff
  linear_combination (rho-1)*j+(size k-size d)*rho_eq

theorem exchange_log (hx : x≠0) (hz : z≠0) (hy : y≠0)
    (eq : x*z=y^3+d) (small : |d| ≤ |y|^3) : size x+size z ≤ 1+3*size y := by
  have q : |x*z| ≤ |2*y^3| := by
    rw [eq,abs_mul,abs_of_pos (show (0:ℤ)<2 by decide),abs_pow]
    have g := abs_add_le (y^3) d
    rw [abs_pow] at g
    omega
  have a := size_mono (mul_ne_zero hx hz) q
  rw [size_mul hx hz,size_mul (by decide) (pow_ne_zero 3 hy),size_pow] at a
  simp only [Nat.cast_ofNat] at a
  linarith [size_two]

theorem wall_bound {h d k x y w : ℤ} (v : wall h d x y w) (ek : NotCube k) (ed : NotCube d)
    (e : k*h=d) : size x ≤ rho*size y + coeff k d + 2 := by
  obtain ⟨eq,u⟩ := forward v
  let z := y*w-h*x^2
  change x*z=y^3+d at eq
  have xz : x*z≠0 := by
    intro a
    apply ed (-y)
    linear_combination a-eq
  have hx := left_ne_zero_of_mul xz
  have hz := right_ne_zero_of_mul xz
  have hy : y≠0 := by
    intro a
    have h0 : h≠0 := right_ne_zero_of_mul (e ▸ ed.ne : k*h≠0)
    apply ek (-x)
    apply mul_right_cancel₀ h0
    unfold wall at v
    rw [a] at v
    linear_combination v+e
  have c := coeff_le ek ed e
  by_cases b : |y|^3 ≤ |d|
  · have q : |x*z| ≤ |2*d| := by
      rw [eq,abs_mul,abs_of_pos (show (0:ℤ)<2 by decide)]
      have g := abs_add_le (y^3) d
      rw [abs_pow] at g
      omega
    have a := size_mono xz q
    rw [size_mul hx hz,size_mul (by decide) ed.ne] at a
    nlinarith [size_two,size_nonneg hz,size_nonneg hy,rho_bounds.1]
  by_cases g : |x| ≤ 2*|y|^2
  · have q : |x| ≤ |2*y^2| := by rw [abs_mul,abs_of_pos (show (0:ℤ)<2 by decide),abs_pow]; exact g
    have a := size_mono hx q
    rw [size_mul (by decide) (pow_ne_zero 2 hy),size_pow] at a
    simp only [Nat.cast_ofNat] at a
    nlinarith [size_two,size_nonneg hy,size_nonneg ed.ne,rho_bounds.1]
  have l : |z| < |y| := by
    by_contra! u'
    have j : 2*|y|^2 * |y| < |x| * |z| :=
      (mul_lt_mul_of_pos_right (lt_of_not_ge g) (abs_pos.mpr hy)).trans_le
        (mul_le_mul_of_nonneg_left u' (abs_nonneg x))
    rw [←abs_mul,eq] at j
    have w' := abs_add_le (y^3) d
    rw [abs_pow] at w'
    nlinarith
  have v' := wall_bound u ed (ed.shift ek e) (show d*(h*d)=h*d^2 by ring)
  change size y ≤ rho*size z + coeff d (h*d^2) + 2 at v'
  rw [coeff_move ek ed e] at v'
  have t := mul_le_mul_of_nonneg_left v' (show 0≤3-rho by linarith [rho_bounds.2])
  have j := exchange_log hx hz hy eq (le_of_not_ge b)
  linarith [congrArg (fun u => u * size z) rho_eq,
    congrArg (fun u => u * coeff k d) rho_eq, rho_bounds.1]
termination_by y.natAbs
decreasing_by
  change z.natAbs < y.natAbs
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs];exact l

theorem Hesse.bound {s t : ℤ} (v : Hesse n t s z) (e : NotCube n) :
    size t ≤ rho*size s + size n + 2 := by
  have m : NotCube (-n) := by intro u h;apply e (-u);linear_combination -h
  have h : wall 1 (-n) t s (-3*z) := by unfold wall;rw [v];ring
  have q := wall_bound h m m (by ring)
  rw [show coeff (-n) (-n)=size n by unfold coeff size;rw [abs_neg];ring] at q
  exact q

#print axioms NotCube.shift
#print axioms wall_bound
#print axioms Hesse.bound
end ThreeCubesResearch.ICN

import Dec29ICNTrace

/-! Real growth of the backwards cubic exchanges. -/
namespace ThreeCubesResearch.ICN
open Real

noncomputable def rho : ℝ := (3 + √5)/2
noncomputable def size (x : ℤ) : ℝ := Real.log (|x|:ℤ)

theorem rho_eq : rho^2 = 3*rho - 1 := by
  unfold rho
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]

theorem rho_bounds : 5/2 ≤ rho ∧ rho < 3 := by
  unfold rho
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5),
    Real.sqrt_nonneg (5:ℝ)]

theorem size_nonneg {x : ℤ} (h : x≠0) : 0 ≤ size x :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ |x| by have := abs_pos.mpr h; omega))

theorem log_two : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

variable {a b x y p : ℤ}

theorem size_product (ha : a≠0) (hb : b≠0) (hx : x≠0)
    (e : |x|^3 ≤ 2*|a| * |b|) : 3*size x ≤ 1 + size a + size b := by
  have ha' : (0:ℝ)<(|a|:ℤ) := by exact_mod_cast abs_pos.mpr ha
  have hb' : (0:ℝ)<(|b|:ℤ) := by exact_mod_cast abs_pos.mpr hb
  have hx' : (0:ℝ)<(|x|:ℤ) := by exact_mod_cast abs_pos.mpr hx
  have he : ((|x|:ℤ):ℝ)^3 ≤ 2*(|a|:ℤ)*(|b|:ℤ) := by exact_mod_cast e
  have lt := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) hb'.ne',Real.log_mul (by norm_num) ha'.ne',
    Real.log_pow] at lt
  simp only [Nat.cast_ofNat] at lt
  unfold size
  linarith [log_two]

structure Large (p x y : ℤ) : Prop where
  above : p < |x|
  nz : y ≠ 0
  square : |y|^2 < |x|
  slope : rho * size y ≤ size x + 2

theorem start_large (hp : 2 ≤ p) (j : |a|=1+p) (hs : |x|=1) :
    Large p a x := by
  refine ⟨by omega,abs_pos.mp (by omega),by rw [hs];omega,?_⟩
  have t : size x=0 := by simp [size,hs]
  rw [t]
  linarith [size_nonneg (abs_pos.mp (show 0 < |a| by omega))]

theorem Large.next (v : Large p x y) (hp : 2 ≤ p) (ha : y*a=x^3+p) : Large p a x := by
  have h := v.above
  have hh := v.square
  have hx : x≠0 := abs_pos.mp (by omega)
  have hxy : |y| ≤ |x|-1 := by nlinarith [sq_nonneg (|y|-1)]
  have g : |x|^3 ≤ |a| * |y|+p := by
    rw [←abs_pow, ← abs_mul, mul_comm a, ha]
    have c := abs_sub (x^3+p) p
    rw [show x^3+p-p=x^3 by ring,abs_of_pos (show 0<p by omega)] at c
    exact c
  have sq : |x|^2 < |a| := by
    by_contra! le
    have b := mul_le_mul le hxy (abs_nonneg y) (sq_nonneg |x|)
    nlinarith
  refine ⟨by nlinarith,hx,sq,?_⟩
  have l : |x|^3 ≤ 2*|a| * |y| := by
    have hy : 1 ≤ |y| := by have := abs_pos.mpr v.nz; omega
    nlinarith [mul_le_mul_of_nonneg_left hy (abs_nonneg a)]
  have w := size_product (abs_pos.mp (show 0 < |a| by nlinarith)) v.nz hx l
  have lk := mul_le_mul_of_nonneg_left v.slope (show 0≤3-rho by linarith [rho_bounds.2])
  linarith [congrArg (fun u => u * size y) rho_eq,rho_bounds.1]

#print axioms rho_eq
#print axioms start_large
#print axioms Large.next

end ThreeCubesResearch.ICN

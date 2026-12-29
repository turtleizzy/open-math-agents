import Dec29ICNSlice

/-! The constructed rows cannot be repaired at the same z and comparable sum. -/
namespace ThreeCubesResearch.ICN

variable {n x y z t s u b : ℤ}

theorem sum_gap (e : n=x^3+y^3+z^3) (hn : NotCube n)
    (d : x+y+z=u) (a : |u| ≤ |z|) :
    3*(|z|-|u|)^2 ≤ 2*(|n|+|u|^3) := by
  have h : u^3-n = 3*(x+y)*(y+z)*(z+x) := by rw [e,←d];ring
  have h0 : 3*(x+y)*(y+z)*(z+x)≠0 := by rw [←h];exact sub_ne_zero.mpr (hn u).symm
  have p : 1 ≤ |y+z| := by have := abs_pos.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul h0));omega
  have q : 1 ≤ |z+x| := by have := abs_pos.mpr (right_ne_zero_of_mul h0);omega
  have r : |z|-|u| ≤ |x+y| := by
    have j := abs_sub u (x+y)
    rw [show u-(x+y)=z by omega] at j
    omega
  have l : |z|-|u| ≤ 2 * |y+z| * |z+x| := by
    have j := abs_add_le (y+z) (z+x)
    have k := abs_sub (y+z+(z+x)) u
    rw [show y+z+(z+x)-u=z by omega] at k
    have i := mul_le_mul_of_nonneg_left q (abs_nonneg (y+z))
    have m := mul_le_mul_of_nonneg_right p (abs_nonneg (z+x))
    linarith
  have w := mul_le_mul r l (sub_nonneg.mpr a) (abs_nonneg (x+y))
  have k := abs_sub (u^3) n
  rw [h,abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℤ)<3 by decide),abs_pow] at k
  linarith

theorem row_gap (e : n=x^3+y^3+z^3) (hn : NotCube n)
    (d : x+y+z=u) (a : |u|≤b) (p : |n|≤b) (q : 2*b< |z|) :
    3*|z|^2 ≤ 16*b^3 := by
  have w := sum_gap e hn d (by have := abs_nonneg u;omega)
  have g := pow_le_pow_left₀ (abs_nonneg u) a 3
  have v := pow_le_pow_right₀
    (show 1 ≤ b by have := abs_pos.mpr hn.ne;omega) (show 1≤3 by decide)
  have k := pow_le_pow_left₀ (abs_nonneg z) (show |z| ≤ 2*(|z|-|u|) by omega) 2
  nlinarith

theorem high_slope (v : Hit n t s z) (hb : 1 ≤ b)
    (h : 2*(size b+2) < size s) : b*|s|^2 < |t| := by
  by_contra! j
  have k : |t| ≤ |b*s^2| := by rw [abs_mul,abs_pow,abs_of_pos (show 0<b by omega)];exact j
  have l := size_mono (abs_pos.mp (show 0< |t| by have := v.high.above;have := abs_nonneg n;omega)) k
  rw [size_mul (by omega) (pow_ne_zero 2 v.high.nz),size_pow] at l
  simp only [Nat.cast_ofNat] at l
  linarith [mul_le_mul_of_nonneg_right rho_bounds.1 (size_nonneg v.high.nz),v.high.slope]

theorem Hit.excludes (v : Hit n t s z) (hn : NotCube n) (h : 48+|n|< |s|)
    (hb : 1 ≤ b) (w : 216*b^3*|s|^2 < |t|) :
    ∀ x y, |x+y+z|≤b*|t| → n≠x^3+y^3+z^3 := by
  intro x y j e
  have n0 := abs_nonneg n
  have t0 := abs_pos.mpr (v.base.nz hn).1
  have g := (v.abs_lower h).1
  have f : 2*(b*|t|) < |z| := by
    have a : b≤b^3 := by simpa using pow_le_pow_right₀ hb (by decide : 1≤3)
    have c : |s|≤|s|^2 := by nlinarith
    have p := mul_le_mul a c (abs_nonneg s) (pow_nonneg (by omega : 0≤b) 3)
    have q : 12*b*|s| < |t| := by linarith [mul_nonneg (by omega : 0≤b) (abs_nonneg s)]
    apply lt_of_mul_lt_mul_left _ (show 0≤6*|s| by omega)
    linarith [mul_lt_mul_of_pos_right q t0]
  have r := row_gap e hn rfl j
    (by nlinarith [v.high.above]) f
  have m := pow_le_pow_left₀ (sq_nonneg |t|) g 2
  have k := mul_le_mul_of_nonneg_left r (sq_nonneg |s|)
  have i := mul_lt_mul_of_pos_right w (pow_pos t0 3)
  nlinarith only [k,m,i,mul_nonneg (pow_nonneg (by omega : 0≤b) 3)
    (mul_nonneg (sq_nonneg |s|) (pow_nonneg t0.le 3))]

#print axioms sum_gap
#print axioms high_slope
#print axioms Hit.excludes
end ThreeCubesResearch.ICN

namespace ThreeCubesResearch.ICN

theorem escape {n b : ℤ} (hn : NotCube n) (hb : 1 ≤ b) (B : ℤ) :
    ∃ t s z, Hit n t s z ∧ B < |s| ∧ (2+Real.sqrt 5)*size s ≤ size z + 9 ∧
      ∀ x y, |x+y+z|≤b*|t| → n≠x^3+y^3+z^3 := by
  obtain ⟨a,ha⟩ := exists_int_gt (Real.exp (2*(size (216*b^3)+2)))
  have n2 : 2 ≤ |n| := by
    have x := hn.ne
    have y := hn 1
    have u := hn (-1)
    norm_num at y u
    rcases le_total n 0 with h|h
    · rw [abs_of_nonpos h];omega
    rw [abs_of_nonneg h];omega
  obtain ⟨t,s,z,v,j⟩ := supply n2 (max B (max (48+|n|) a))
  have l : 48+|n| < |s| := by omega
  have g : 2*(size (216*b^3)+2) < size s := by
    have p : (0:ℝ) < (|s|:ℤ) := by exact_mod_cast abs_pos.mpr v.high.nz
    unfold size
    rw [←Real.exp_lt_exp, Real.exp_log p]
    exact ha.trans (by exact_mod_cast (show a < |s| by omega))
  have h : 1 ≤ 216*b^3 := by have := one_le_pow₀ hb (n:=3);omega
  exact ⟨t,s,z,v,by omega,v.lower l,v.excludes hn l hb (high_slope v h g)⟩

#print axioms escape
end ThreeCubesResearch.ICN

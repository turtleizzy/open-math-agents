import Dec29ICNBound

/-! Sharp power of the integer error on one slice of the cube and norm equation. -/
namespace ThreeCubesResearch.ICN

def Slice (n x y z d : ℤ) : Prop :=
  n = z^3+d*(x^2-x*y+y^2) ∧ x+y-d = 3*(x+z)

variable {n x y z d t s : ℤ}

theorem Hesse.row (e : Hesse n t s z) : Slice n (-s-z) (t-s) z (t+s-z) := by
  unfold Slice
  rw [e]
  constructor <;> ring

theorem Slice.hesse (u : Slice n x y z d) : Hesse n (y-x-z) (-x-z) z := by
  unfold Hesse
  rw [u.1,show d=x+y-3*(x+z) by have := u.2; omega]
  ring

theorem Hesse.nz (e : Hesse n t s z) (hn : NotCube n) : t≠0 ∧ s≠0 := by
  unfold Hesse at e
  constructor
  · rintro rfl
    exact hn s (by simpa using e)
  rintro rfl
  exact hn t (by simpa using e)

theorem Hesse.abs_sum (e : Hesse n t s z) :
    3 * |t| * |s| * |z| ≤ |n| + |t|^3 + |s|^3 := by
  have j := abs_sub (n-t^3) (s^3)
  rw [show n-t^3-s^3=3*t*s*z by rw [e];ring,
    abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℤ)<3 by decide),abs_pow] at j
  have i := abs_sub n (t^3)
  rw [abs_pow] at i
  omega

theorem Hesse.abs_bound (e : Hesse n t s z) (hn : NotCube n) (o : |s| ≤ |t|) :
    |s| * |z| ≤ |n| * |t|^2 := by
  have g : 1 ≤ |n| := by have := abs_pos.mpr hn.ne;omega
  have h : 1 ≤ |t| := by have := abs_pos.mpr (e.nz hn).1;omega
  have a := pow_le_pow_left₀ (abs_nonneg s) o 3
  have l := pow_le_pow_left₀ (show (0:ℤ)≤1 by decide) h 3
  have p := mul_le_mul_of_nonneg_left l (abs_nonneg n)
  have q := mul_le_mul_of_nonneg_right g (pow_nonneg (abs_nonneg t) 3)
  apply le_of_mul_le_mul_left _ (show 0<3 * |t| by omega)
  nlinarith only [p,q,a,e.abs_sum]

theorem Hesse.log_upper (e : Hesse n t s z) (hn : NotCube n) (hz : z≠0)
    (o : |s| ≤ |t|) : size s + size z ≤ size n + 2*size t := by
  obtain ⟨ht,hs⟩ := e.nz hn
  have j := e.abs_bound hn o
  rw [←abs_mul,←abs_pow,←abs_mul] at j
  have h := size_mono (mul_ne_zero hs hz) j
  rw [size_mul hs hz,size_mul hn.ne (pow_ne_zero 2 ht),size_pow] at h
  simpa only [Nat.cast_ofNat] using h

theorem Slice.upper (u : Slice n x y z d) (hn : NotCube n) (hz : z≠0) :
    size z ≤ (2+Real.sqrt 5)*size (x+z) + 3*size n + 4 := by
  have e := u.hesse
  have eq : size (x+z) = size (-x-z) := by
    rw [show -x-z = -(x+z) by ring]; simp only [size,abs_neg]
  rw [eq]
  rcases le_total |-x-z| |y-x-z| with o|o
  · have l := e.bound hn
    unfold rho at l
    linarith [e.log_upper hn hz o]
  have g : Hesse n (-x-z) (y-x-z) z := by
    unfold Hesse
    rw [e]
    ring
  have u' := g.log_upper hn hz o
  obtain ⟨hs,ht⟩ := g.nz hn
  linarith [size_nonneg hn.ne,size_nonneg ht,
    mul_nonneg (Real.sqrt_nonneg 5) (size_nonneg hs)]

theorem Hesse.abs_rev (e : Hesse n t s z) :
    |t|^3 ≤ |n| + |s|^3 + 3 * |t| * |s| * |z| := by
  have j := abs_sub (n-s^3) (3*t*s*z)
  rw [show n-s^3-3*t*s*z=t^3 by rw [e];ring,abs_pow,abs_mul,abs_mul,abs_mul,
    abs_of_pos (show (0:ℤ)<3 by decide)] at j
  have i := abs_sub n (s^3)
  rw [abs_pow] at i
  omega

theorem Hit.abs_lower (v : Hit n t s z) (h : 48+|n| < |s|) :
    |t|^2 ≤ 6 * |s| * |z| ∧ 8 * |t| < |z| := by
  have h1 := v.high.square
  have h0 := abs_nonneg n
  have h3 := abs_nonneg s
  have h2 : 48 * |s| < |t| := by nlinarith
  have a : |n| ≤ |s|^3 := by nlinarith [pow_le_pow_right₀ (show 1 ≤ |s| by omega) (by decide : 1≤3)]
  have b := pow_le_pow_left₀ (show (0:ℤ) ≤ 2 * |s| by omega) (show 2 * |s| ≤ |t| by omega) 3
  have g : |t|^2 ≤ 6 * |s| * |z| := by
    apply le_of_mul_le_mul_left _ (show 0 < |t| by omega)
    nlinarith [v.base.abs_rev]
  refine ⟨g,?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 6 * |s| by omega)
  nlinarith [mul_lt_mul_of_pos_right h2 (show 0 < |t| by omega)]

theorem Hit.lower (v : Hit n t s z) (h : 48+|n| < |s|) :
    (2+Real.sqrt 5)*size s ≤ size z + 9 := by
  obtain ⟨a,b⟩ := v.abs_lower h
  have t0 : t≠0 := abs_pos.mp (by have := v.high.above; have := abs_nonneg n;omega)
  have z0 : z≠0 := abs_pos.mp (by have := abs_nonneg t;omega)
  have j : |t^2| ≤ |6*s*z| := by
    rw [abs_pow,abs_mul,abs_mul,abs_of_pos (show (0:ℤ)<6 by decide)]
    exact a
  have k := size_mono (pow_ne_zero 2 t0) j
  rw [size_pow,size_mul (mul_ne_zero (by decide) v.high.nz) z0,
    size_mul (by decide) v.high.nz] at k
  simp only [Nat.cast_ofNat] at k
  have l := v.high.slope
  unfold rho at l
  have w : size 6 ≤ 5 := by
    have e := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)
    norm_num [size]
    linarith
  linarith

theorem construct (hn : 2≤ |n|) (B : ℤ) :
    ∃ x y z d, Slice n x y z d ∧ B < |x+z| ∧ x+z≠0 ∧
      4 * |y| < |z| ∧ 2 * |d+z| < |z| ∧
      (2+Real.sqrt 5)*size (x+z) ≤ size z + 9 := by
  obtain ⟨t,s,z,v,h⟩ := supply hn (max B (48+|n|))
  have j : 48+|n| < |s| := by omega
  have g := (v.abs_lower j).2
  have a : |s| < |t| := by nlinarith [v.high.square]
  refine ⟨-s-z,t-s,z,t+s-z,v.base.row,?_⟩
  rw [show -s-z+z= -s by ring,show t+s-z+z=t+s by ring,abs_neg]
  have k := abs_add_le t s
  have w := abs_sub t s
  exact ⟨by omega,neg_ne_zero.mpr v.high.nz,by omega,by omega,by simpa [size] using v.lower j⟩

#print axioms Slice.upper
#print axioms construct
end ThreeCubesResearch.ICN

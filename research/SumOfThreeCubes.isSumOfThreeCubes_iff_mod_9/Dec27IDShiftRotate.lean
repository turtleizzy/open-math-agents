import Dec27IDShiftUnit
import Dec27IDShiftPell
import Dec27IDShiftGap

/-! Cubic units rotate a valid auxiliary point into Pell positions. -/
namespace ThreeCubesResearch.IDShift
open Filter NormGrid Topology
noncomputable section
variable {n x y z : ℤ} {θ : ℝ} {A U : Vec ℤ}

def rotate (n : ℤ) (A U : Vec ℤ) (k : ℕ) : Vec ℤ := mul n A (power n U k)

theorem rotate_norm (hu : N n U=1) (A : Vec ℤ) (k : ℕ) :
    N n (rotate n A U k)=N n A := by
  rw [rotate,NormGrid.norm_mul,power_unit hu,mul_one]

theorem Q_rotate (hx : θ^3=n) (hu : N n U=1) (he : 1<E θ U) (ha : E θ A≠0) (k : ℕ) :
    Q θ (rotate n A U k)=Q θ A/(E θ U)^k := by
  have h := E_factor hx (rotate n A U k)
  rw [rotate_norm hu,E_factor hx,rotate,E_mul hx,E_power hx] at h
  rw [eq_div_iff (pow_ne_zero k (by linarith : E θ U≠0))]
  apply mul_left_cancel₀ ha
  unfold rotate
  linear_combination -h

theorem rotate_limit (hx : θ^3=n) (hu : N n U=1) (he : 1<E θ U) (ha : E θ A≠0) :
    Tendsto (fun k => 3*(rotate n A U k).t*θ^2-E θ (rotate n A U k)) atTop (𝓝 0) := by
  have l : Tendsto (fun k => Q θ (rotate n A U k)) atTop (𝓝 0) := by
    simp only [Q_rotate hx hu he ha]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt he)
  have t := (l.const_mul 4).sqrt
  rw [mul_zero,Real.sqrt_zero] at t
  refine squeeze_zero_norm (fun k => ?_) t
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt (Q_bound _ _)

def rotDisc (n x y z : ℤ) (A U : Vec ℤ) (k : ℕ) : ℤ :=
  disc n (rotate n A U k).t x y z

theorem rotDisc_limit (hx : θ^3=n) (hu : N n U=1) (he : 1<E θ U) (ha : E θ A≠0) (x y z : ℤ) :
    Tendsto (fun k => (rotDisc n x y z A U k:ℝ)-((y:ℝ)+z)*θ*E θ A/3*(E θ U)^k)
      atTop (𝓝 ((-((y+z)*x):ℤ):ℝ)) := by
  convert ((rotate_limit hx hu he ha).const_mul (((y:ℝ)+z)*θ/3)).add_const (-(((y:ℝ)+z)*x)) using 2
  · rename_i k
    simp only [rotDisc,disc,rotate,E_mul hx,E_power hx]
    push_cast
    rw [←hx]
    ring
  · push_cast
    ring

theorem signE (hx : θ^3=n) (hs : 0<(y+z)*(n*N n A)) :
    0<((y:ℝ)+z)*θ*E θ A/3 := by
  have h : 0<((y:ℝ)+z)*((n:ℝ)*(N n A:ℤ)) := by exact_mod_cast hs
  rw [E_factor hx,←hx] at h
  refine div_pos ?_ (by norm_num)
  by_contra! e
  have hle := mul_nonpos_of_nonpos_of_nonneg e (mul_nonneg (sq_nonneg θ) (Q_nonneg θ A))
  linarith

theorem rotDisc_big (hn : ReciprocalPlane.Noncube n) (hx : θ^3=n) (hu : N n U=1)
    (he : 1<E θ U) (hx0 : x≠0) (hs : 0<(y+z)*(n*N n A)) (H : ℤ) :
    ∀ᶠ k in atTop, H<rotDisc n x y z A U k ∧
      ¬IsSquare (rotDisc n x y z A U k * rotDisc n x y z A U (k+2)) := by
  have hC := signE hx hs
  have ha : E θ A≠0 := by intro h;rw [h,mul_zero,zero_div] at hC;exact lt_irrefl _ hC
  have hs0 : y+z≠0 := by intro h;rw [h,zero_mul] at hs;omega
  have l := rotDisc_limit hx hu he ha x y z
  have h := square_gap hC he (unit_gap hn hx hu he (neg_ne_zero.mpr (mul_ne_zero hs0 hx0))) l
  have t : Tendsto (fun k => (rotDisc n x y z A U k:ℝ)) atTop atTop := by
    have h' := (tendsto_pow_atTop_atTop_of_one_lt he).const_mul_atTop hC
    simpa only [sub_add_cancel] using l.add_atTop h'
  filter_upwards [h,t.eventually (eventually_gt_atTop (H:ℝ))] with i hi hj
  exact ⟨by exact_mod_cast hj,hi⟩

#print axioms rotate_limit
#print axioms rotDisc_big
end
end ThreeCubesResearch.IDShift

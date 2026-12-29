import Dec29FXMeshLevel

/-! A bounded-ratio step and a long frozen interval on a separated solution. -/
namespace ThreeCubesResearch.FX.Mesh

open ThreeCubesResearch.Stride

variable {q r : ℕ} {n a b D : ℤ} {x y z : Vec}

def cost (D : ℤ) := 144*(C D)^2
def cutoff (D : ℤ) := 16*cost D + D

theorem active (h : Level q n D a b x) (x0 : congr q y x)
    (hit : (q:ℤ)^2 ∣ cube y-n) (hit' : (q:ℤ)^2 ∣ cube z-n)
    (eq : congr q z y) (ne : z≠y) :
    (q:ℤ)^4 ≤ (cost D * sz (z-y))^3 := by
  unfold congr at eq
  choose w hw using eq
  have diff : z-y=(q:ℤ) • w := funext hw
  have ny : w ≠ 0 := by intro e;rw [e,smul_zero] at diff;exact ne (sub_eq_zero.mp diff)
  have e : z=y+(q:ℤ) • w := sub_eq_iff_eq_add'.mp diff
  rw [e] at hit'
  have hy := (hit_move h.pos hit w).mp hit'
  have rev : congr q x y := by intro i;rw [←neg_sub];exact dvd_neg.mpr (x0 i)
  have tt : ortho q a b ((3:ℤ) • w) := by
    rw [tangent h]
    have t := rev.grad.pairing w
    change (q:ℤ) ∣ polar w x-polar w y at t
    rw [show polar ((3:ℤ) • w) x=3*(polar w x-polar w y)+3*polar w y by simp [polar];ring]
    exact dvd_add (dvd_mul_of_dvd_right t _) hy
  have nz : (3:ℤ) • w ≠ 0 := by
    intro e0
    apply ny
    ext i
    have t := congrFun e0 i
    simp at t
    exact t
  obtain ⟨L,lp,lo,hi⟩ := cube_root q (by exact_mod_cast h.pos)
  have l := short_tangent h.pos h.sep h.width lp lo hi tt nz
  change L ≤ 48*C D^2*sz ((3:ℤ) • w) at l
  rw [sc_sz] at l
  norm_num at l
  have t : L ≤ cost D * sz w := by unfold cost;linarith
  rw [diff,sc_sz,abs_of_nonneg (by positivity : (0:ℤ) ≤ q),mul_left_comm (cost D),mul_pow,
    show (q:ℤ)^4=(q:ℤ)^3*q by ring]
  exact mul_le_mul_of_nonneg_left (lo.trans (pow_le_pow_left₀ (by omega) t 3)) (by positivity)

theorem idle (h : Level q n D a b x) (x0 : congr q y x)
    (hit : (q:ℤ)^2 ∣ cube y-n) (hit' : (q:ℤ)^2 ∣ cube z-n)
    (eq : congr q z y) (ratio : r ≤ 4*q)
    (sy : (cutoff D*sz y)^3 < (q:ℤ)^4)
    (sz' : (cutoff D*sz z)^3 < (r:ℤ)^4) : z=y := by
  by_contra ne
  have h1 := active h x0 hit hit' eq ne
  let R := max (sz y) (sz z)
  have pos : (0:ℤ) ≤ cost D := by unfold cost;positivity
  have hd := h.width
  have h2 : cost D * sz (z-y) ≤ cost D*(2*R) :=
    mul_le_mul_of_nonneg_left ((sub_sz _ _).trans (by unfold R;omega)) pos
  have hr : 0 ≤ R := (sz_nonneg _).trans (le_max_left _ _)
  have cut : 16*cost D ≤ cutoff D := by unfold cutoff;omega
  have s : 8*(cost D*sz (z-y)) ≤ cutoff D * R := by
    linarith [mul_le_mul_of_nonneg_right cut hr]
  have hh := pow_le_pow_left₀ (mul_nonneg (by decide : (0:ℤ) ≤ 8)
    (mul_nonneg pos (sz_nonneg _))) s 3
  have h3 := pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ r)
    (show (r:ℤ) ≤ 4*q by exact_mod_cast ratio) 4
  rcases max_choice (sz y) (sz z) with l|l <;> unfold R at hh <;> rw [l] at hh <;>
    linarith [show (0:ℤ) ≤ (q:ℤ)^4 by positivity]

theorem frozen (h : Level q n D a b x) (x0 : congr q y x)
    (big : 1 < q) : (q:ℤ)^2 ≤ (D*sz y ^ 2)^3 := by
  have rev : congr q x y := by intro i;rw [←neg_sub];exact dvd_neg.mpr (x0 i)
  have hy : y 2 ≠ 0 := by
    intro e
    have g := rev 2
    rw [e,sub_zero] at g
    have h1 := h.unit
    obtain ⟨i,j,eq⟩ := h1
    have d : (q:ℤ) ∣ 1 := eq ▸ dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right g _)
    exact (by omega : (1:ℤ) < q).not_ge (Int.le_of_dvd (by decide) d)
  have nz : Grad y ≠ 0 := by intro e;have t := congrFun e 2;simp [Grad,hy] at t
  have l := h.sep _ (rev.grad.subst h.line) nz
  have ss : sz (Grad y) ≤ sz y^2 := by
    apply bound
    intro i
    unfold Grad
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (coord _ _) 2
  have hd := h.width
  exact l.trans (pow_le_pow_left₀ (mul_nonneg hd.le (sz_nonneg _))
    (mul_le_mul_of_nonneg_left ss hd.le) 3)

#print axioms active
#print axioms idle
#print axioms frozen

end ThreeCubesResearch.FX.Mesh

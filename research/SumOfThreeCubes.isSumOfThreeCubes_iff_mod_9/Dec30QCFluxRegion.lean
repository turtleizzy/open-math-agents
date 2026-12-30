import Dec30QCFluxBounds

/-! A stable coefficient ball at a small rational radius. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


variable {N t y : ℚ}

def rad (N : ℚ) : ℚ := 1/N^2

def kappa (l m : ℚ) : ℚ := (3*m^2+1-4*l^3)/12

structure Region (l m a N : ℚ) : Prop where
  scale : Scale l m a
  big : 24 ≤ N
  den : |a| ≤ N
  const : |-a^3/3| ≤ N
  linear : |l*a^2| ≤ N
  quad : |m| + |l^2*a| ≤ N
  cube : |kappa l m| ≤ N

def step (l m a : ℚ) (P : Poly) : Poly :=
  C (-a^3/3)*X^3 + C (l*a^2)*X^2*P -
    (C m+C (l^2*a)*X)*P^2 - C (kappa l m)*P^3

theorem Region.pos (u : Region l m a N) : 0 < N := by linarith [u.big]

theorem Region.rad_pos (u : Region l m a N) : 0 < rad N := by
  have := u.pos
  unfold rad
  positivity

theorem Region.rad_num (u : Region l m a N) : N*rad N ≤ 1/24 := by
  unfold rad
  have := u.pos
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [u.big]

theorem Region.rad_le (u : Region l m a N) : rad N ≤ 1 := by
  nlinarith [u.rad_num,u.big,u.rad_pos]

theorem Region.scaled (u : Region l m a N) : |a| * rad N ≤ 1 :=
  (mul_le_mul_of_nonneg_right u.den u.rad_pos.le).trans
    (u.rad_num.trans (by norm_num))

theorem Region.middle (u : Region l m a N) :
    mass (rad N) (C m+C (l^2*a)*X) ≤ N := by
  apply le_trans (mass_add u.rad_pos.le _ _)
  rw [mass_C,mass_C_mul,mass_X]
  exact (add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) u.rad_le)).trans u.quad

theorem Region.step_mass (u : Region l m a N) (hp : mass (rad N) P ≤ rad N) :
    mass (rad N) (step l m a P) ≤ rad N := by
  have hr := u.rad_pos.le
  have hA : mass (rad N) (C (-a^3/3)*X^3) ≤ N*(rad N)^3 := by
    rw [mass_monomial]
    exact mul_le_mul_of_nonneg_right u.const (pow_nonneg hr _)
  have hB : mass (rad N) (C (l*a^2)*X^2) ≤ N*(rad N)^2 := by
    rw [mass_monomial]
    exact mul_le_mul_of_nonneg_right u.linear (pow_nonneg hr _)
  have hC : mass (rad N) (C (kappa l m)) ≤ N := by rw [mass_C]; exact u.cube
  unfold step
  apply le_trans (mass_sub hr _ _)
  apply le_trans (add_le_add (mass_sub hr _ _) (prod_sup hr hC (power_sup hr hp 3)))
  apply le_trans (add_le_add (add_le_add (mass_add hr _ _)
    (prod_sup hr u.middle (power_sup hr hp 2))) le_rfl)
  apply le_trans (add_le_add (add_le_add (add_le_add hA (prod_sup hr hB hp)) le_rfl) le_rfl)
  have h₂ := mul_le_mul_of_nonneg_right u.rad_num hr
  have h₃ := mul_le_mul_of_nonneg_right h₂ hr
  nlinarith only [h₂,h₃,hr,mul_le_of_le_one_right hr u.rad_le]

theorem eval_step (l m a x : ℚ) (P : Poly) :
    12*(P.eval x-(step l m a P).eval x) = cubic l m (a*x) (P.eval x) 1 := by
  unfold step kappa cubic
  simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

#print axioms Region.step_mass
#print axioms eval_step

end
end Flux

end ThreeCubesResearch.QC

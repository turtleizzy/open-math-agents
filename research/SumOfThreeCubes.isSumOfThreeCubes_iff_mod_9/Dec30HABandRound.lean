import Dec30HABandPad

/-! Scale the marks down before simultaneous approximation. The rounding error on lifting back costs only two powers. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Band

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}
open Port
variable {R G N H s u h : ℕ} {w z' : ℤ}


def quotient (N k a : ℕ) (z : ℤ) := a*z / (N:ℤ)^(2*k)

theorem round (v : 2 ≤ N) (s : 3 ≤ u) (d : 24*u ≤ R) (hx : h ≤ N^(R-24*u+1))
    (b : |w| ≤ (N:ℤ)^(2*u-3)) (cp : c ≤ N)
    (g : (N:ℤ)^(2*R) ∣ t-w*h*quotient N k a z) (small : |t| ≤ (N:ℤ)^(2*R-20*u-3)) :
    ∃ y : ℤ, (N:ℤ)^(2*(R+k)) ∣ y-w*((c*(a*h):ℕ):ℤ)*z ∧
      |y| ≤ (N:ℤ)^(2*(R+k)-20*u-1) := by
  let D := (N:ℤ)^(2*k)
  let e := a*z % D
  have dp : 0 < D := by unfold D;positivity
  have r : |e| ≤ D := by
    rw [abs_of_nonneg (Int.emod_nonneg _ dp.ne')]
    exact (Int.emod_lt_of_pos _ dp).le
  have eq : e+D*quotient N k a z = a*z := Int.emod_add_mul_ediv _ _
  let j := 2*(R+k)-20*u-3
  have np : (1:ℤ) ≤ N := by omega
  have m : |D*t| ≤ (N:ℤ)^j := by
    rw [abs_mul,abs_of_pos dp]
    apply (mul_le_mul_of_nonneg_left small dp.le).trans
    unfold D
    rw [←pow_add]
    exact pow_le_pow_right₀ np (by unfold j;omega)
  have l : |w*h*e| ≤ (N:ℤ)^j := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg h)]
    have hg : (h:ℤ) ≤ (N:ℤ)^(R-24*u+1) := by exact_mod_cast hx
    apply (mul_le_mul (mul_le_mul b hg (by positivity) (by positivity)) r
      (by positivity) (by positivity)).trans
    unfold D
    rw [←pow_add,←pow_add]
    exact pow_le_pow_right₀ np (by unfold j;omega)
  refine ⟨c*(D*t+w*h*e),?_,?_⟩
  · rw [mul_add 2,pow_add]
    obtain ⟨x,f⟩ := g
    refine ⟨c*x,?_⟩
    push_cast
    unfold D at *
    linear_combination (c:ℤ)*w*h*eq+(c:ℤ)*(N:ℤ)^(2*k)*f
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg c)]
  apply (mul_le_mul (by exact_mod_cast cp : (c:ℤ) ≤ (N:ℤ))
    ((abs_add_le ..).trans (add_le_add m l)) (by positivity) (by positivity)).trans
  rw [←two_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show (2:ℤ) ≤ N by omega) (show (0:ℤ) ≤ (N:ℤ)^j by positivity))
      (show (0:ℤ) ≤ N by positivity)).trans
  rw [←pow_succ',←pow_succ']
  exact pow_le_pow_right₀ np (by unfold j;omega)

#print axioms round

end Band

end
end ThreeCubesResearch.HA

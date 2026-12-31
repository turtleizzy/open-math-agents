import Dec31ACBand
import Mathlib.NumberTheory.Chebyshev

/-! A fully explicit lower bound for the product of the primes used in one scale. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

open FX.Mesh
variable {p q r h b₀ : ℕ} {U : Vec}

open Finset
open scoped Classical

variable {I : Finset ℕ} {L : ℕ}
  {T F : ℕ → Vec} {a₀ : ℕ → ℤ}

variable {M Y₀ c₀ d₀ k₀ t₀ : ℕ}

variable {J E : Finset ℕ} {S : ℕ → Vec} {b₁ : ℕ}

open Real

theorem log_bound {x : ℝ} (l : 262144 ≤ x) : log x ≤ √x / 16 := by
  have p : 0 < x := by linarith
  have a : 512 ≤ √x := (Real.le_sqrt (by norm_num) p.le).mpr (by linarith)
  have t := log_le_sub_one_of_pos (show 0 < √x / 64 by positivity)
  have b : log 64 = 6*log 2 := by
    rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow];norm_num
  have c : log x = 2*log (√x) := by
    simpa only [Real.sq_sqrt p.le,Nat.cast_ofNat] using (Real.log_pow (√x) 2)
  rw [Real.log_div (by positivity) (by norm_num),b] at t
  linarith only [c,t,Real.log_two_lt_d9,a]

theorem theta_half (l : 262144 ≤ M) :
    (M:ℝ)/2 * log 2 ≤ Chebyshev.theta M := by
  apply le_trans _ (Chebyshev.theta_ge M)
  have a : (262144:ℝ) ≤ M := by exact_mod_cast l
  have x : (0:ℝ) < M := by positivity
  have v := Real.sq_sqrt x.le
  have t := log_bound a
  have u : log ((M:ℝ)+1) ≤ log 2 + log M := by
    rw [←Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have q : 512 ≤ √(M:ℝ) := (Real.le_sqrt (by norm_num) x.le).mpr (by linarith)
  have g := mul_le_mul_of_nonneg_left t (Real.sqrt_nonneg (M:ℝ))
  have r := mul_le_mul_of_nonneg_left q (Real.sqrt_nonneg (M:ℝ))
  have z := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le x.le
  linarith only [u,t,g,v,r,z,a,Real.log_two_lt_d9]

def bandLimit (j : ℕ) := 4000000*j

theorem mass (p : 1 ≤ k) :
    (((2:ℕ)^k)^2)^blocks < primorial (bandLimit k) := by
  let M := bandLimit k
  have l : 262144 ≤ M := by unfold M bandLimit;omega
  have q : 0 < (primorial M:ℝ) := by exact_mod_cast primorial_pos M
  apply (Nat.cast_lt (α:=ℝ)).mp
  apply (Real.log_lt_log_iff (by positivity) q).mp
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_pow,Real.log_pow,Real.log_pow]
  have h := theta_half l
  rw [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast] at h
  apply lt_of_lt_of_le _ h
  have g : (0:ℝ) < k := by exact_mod_cast p
  have w : 0 < log 2 := Real.log_pos (by norm_num)
  unfold M bandLimit blocks
  push_cast
  linarith only [mul_pos g w]

#print axioms mass

end
end ThreeCubesResearch.AC

import Dec29StrideModulus
import Dec29StridePath

/-! Subexponential freedom in the choice of integer representatives implies the required step bounds. -/
namespace ThreeCubesResearch.Stride

theorem sq_le {j : ℕ} (h : 4≤ j) : j^2 ≤ 2^j := by
  induction j, h using Nat.le_induction with
  | base => decide
  | succ i l ih =>
    rw [pow_succ 2 i]
    nlinarith

theorem jump_small {c j : ℕ} (hc : 0< c) (hj : (c+4)*c≤ j) :
    jump (j+1) ≤ 2^(j/c+1) ∧ (j+1)/c ≤ j/c+1 := by
  have h := (Nat.le_div_iff_mul_le hc).mpr hj
  have l : j < (j/c+1)*c := (Nat.div_lt_iff_lt_mul hc).mp (by omega)
  constructor
  · rw [pow_succ']
    exact (jump_le j).trans (Nat.mul_le_mul_left 2
      (le_trans (show j+1 ≤ (j/c)^2 by nlinarith) (sq_le (by omega))))
  · rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hc]
    nlinarith

def Slim (T : ℕ → Vec) : Prop :=
  ∀ c : ℕ, 0< c → ∃ J, ∀ j ≥ J, ∀ i, |T j i| ≤ (modulus j:ℤ)*2^(j/c)

variable {s : Path}

theorem Slim.size (h : Slim s.T) :
    ∃ J, ∀ j ≥ J, Width (4*j) (s.T j) := by
  obtain ⟨K,b⟩ := h 1 (by decide)
  refine ⟨K,?_⟩
  intro j l i
  have g : (modulus j:ℤ) ≤ 2^(2*j) := by exact_mod_cast upper j
  refine (b j l i).trans ((mul_le_mul_of_nonneg_right g (by positivity)).trans ?_)
  rw [←pow_add]
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem Slim.step_one {c j : ℕ} (cpos : 0 < c) (lj : (c+4)*c ≤ j)
    (m : s.q j=(modulus j:ℤ))
    (a : ∀ i, |s.T j i| ≤ (modulus j:ℤ)*2^(j/c))
    (b : ∀ i, |s.T (j+1) i| ≤ (modulus (j+1):ℤ)*2^((j+1)/c)) :
    Width (2*(j/c)+3) (s.step j) := by
  intro i
  obtain ⟨g,f⟩ := jump_small cpos lj
  have pos : 0 < (modulus j:ℤ) := by exact_mod_cast modulus_pos j
  have diff : s.T (j+1) i-s.T j i=(modulus j:ℤ)*s.step j i := by
    rw [s.next,Pi.add_apply,Pi.smul_apply,smul_eq_mul,m]
    ring
  unfold Bits
  apply le_of_mul_le_mul_left _ pos
  rw [←abs_of_pos pos,←abs_mul,abs_of_pos pos,←diff]
  refine (abs_sub _ _).trans ((add_le_add (b i) (a i)).trans ?_)
  rw [modulus,Nat.cast_mul,mul_assoc,←mul_add]
  apply mul_le_mul_of_nonneg_left _ pos.le
  have e : (jump (j+1):ℤ) ≤ 2^(j/c+1) := by exact_mod_cast g
  have u := mul_le_mul e (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) f) (by positivity) (by positivity)
  rw [←pow_add] at u
  have v : (2:ℤ)^(j/c) ≤ 2^(j/c+1+(j/c+1)) := pow_le_pow_right₀ (by decide)
    (le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
  exact (add_le_add u v).trans (by rw [←mul_two,←pow_succ];ring_nf; exact le_rfl)

#print axioms Slim.step_one

end ThreeCubesResearch.Stride

import Dec29BlockPrime
import Dec29BlockAccurate
import Dec29StrideGrowth

/-! One fixed exponential allowance suffices for the step bound. -/
namespace ThreeCubesResearch.Block

open Stride (Vec Width Bits Path Rate)

variable {s : Path}

theorem step_one {c j : ℕ} (cpos : 0 < c) (lj : (c+4)*c ≤ j)
    (m : s.q j=(modulus j:ℤ))
    (a : ∀ i, |s.T j i| ≤ (modulus j:ℤ)*2^(j/c))
    (b : ∀ i, |s.T (j+1) i| ≤ (modulus (j+1):ℤ)*2^((j+1)/c)) :
    Width (2*(j/c)+3) (s.step j) := by
  intro i
  have g : 2*mult j ≤ 2^(j/c+1) := by
    have t := (Nat.le_div_iff_mul_le cpos).mpr lj
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 ((bounds j).2.trans
      ((show j+1 ≤ (j/c)^2 by
        have d : j < (j/c+1)*c := (Nat.div_lt_iff_lt_mul cpos).mp (by omega)
        nlinarith).trans (Stride.sq_le (by omega))))
  have f := (Stride.jump_small cpos lj).2
  have pos : 0 < (modulus j:ℤ) := by exact_mod_cast modulus_pos j
  have diff : s.T (j+1) i-s.T j i=(modulus j:ℤ)*s.step j i := by
    rw [s.next,Pi.add_apply,Pi.smul_apply,smul_eq_mul,m]
    ring
  unfold Bits
  apply le_of_mul_le_mul_left _ pos
  rw [←abs_of_pos pos,←abs_mul,abs_of_pos pos,←diff]
  refine (abs_sub _ _).trans ((add_le_add (b i) (a i)).trans ?_)
  rw [next,Nat.cast_mul,mul_assoc,←mul_add]
  apply mul_le_mul_of_nonneg_left _ pos.le
  have e : ((2*mult j:ℕ):ℤ) ≤ 2^(j/c+1) := by exact_mod_cast g
  have u := mul_le_mul e (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) f) (by positivity) (by positivity)
  rw [←pow_add] at u
  have v : (2:ℤ)^(j/c) ≤ 2^(j/c+1+(j/c+1)) := pow_le_pow_right₀ (by decide)
    (le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
  exact (add_le_add u v).trans (by rw [←mul_two,←pow_succ];ring_nf; exact le_rfl)

def Thin (T : ℕ → Vec) : Prop :=
  ∃ J : ℕ, ∀ j ≥ J, ∀ i, |T j i|≤(modulus j:ℤ)*2^(j/10000000000000)

theorem Thin.steps (h : Thin s.T) (m : ∀ j, s.q j=(modulus j:ℤ)) :
    ∃ K, ∀ j ≥ K, Width (4*j) (s.T j) ∧ Width (j/1000000000000) (s.step j) := by
  obtain ⟨J,b⟩ := h
  let c : ℕ := 10000000000000
  refine ⟨J+(c+4)*c,?_⟩
  intro j l
  have hj : J≤ j := by omega
  constructor
  · intro i
    have g : (modulus j:ℤ) ≤ 2^(2*j) := by exact_mod_cast upper j
    refine (b j hj i).trans ((mul_le_mul_of_nonneg_right g (by positivity)).trans ?_)
    rw [←pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  · apply (step_one (c:=c) (j:=j) (s:=s) (by decide)
        (le_trans (Nat.le_add_left _ _) l) (m j) (b _ hj) (b _ (hj.trans (Nat.le_succ _)))).mono
    unfold c at *
    omega

#print axioms Thin.steps

end ThreeCubesResearch.Block

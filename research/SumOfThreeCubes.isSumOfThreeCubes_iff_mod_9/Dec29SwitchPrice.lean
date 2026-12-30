import Dec29SwitchProject

/-! The two exponent tests for a scalar congruence. -/
namespace ThreeCubesResearch.Switch

open Stride Seven FX.Mesh RootBarrier Block

variable {A W v : Vec} {X E g B d u : ℕ} {K : ℤ}

def Avoid (A W : Vec) (E X : ℕ) (K : ℤ) :=
  ∀ {m j z : ℤ}, (m≠0 ∨ j≠0) → Mark A W (X^592510) m j z →
    ∀ {u d g : ℕ} {G k : ℤ}, u<592510 → 500*u≤307*(d+592510) →
      E.Coprime g → X^d≤ g → (g:ℤ)∣G → 0< G → (X:ℤ)^592510∣k-G*z →
      G*|m|≤ K*(X:ℤ)^u → G*|j|≤ K*(X:ℤ)^u → |k|≤ K*(X:ℤ)^u → False

theorem cheap_mark (x : 0< X) (e : B=X^592510) (a : 500*u≤307*(d+592510))
    (p : X^d≤ g) (b : sz v≤ K*(X:ℤ)^u) :
    sz v^500≤ K^500*(↑(g*B:ℕ):ℤ)^307 := by
  have xx : 1≤(X:ℤ) := by omega
  have gg : (X:ℤ)^(d+592510)≤ ↑(g*B:ℕ) := by
    rw [pow_add,e]
    exact_mod_cast Nat.mul_le_mul_right (X^592510) p
  apply (pow_le_pow_left₀ (sz_nonneg _) b 500).trans
  rw [mul_pow,←pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm 500,mul_comm 307] at a
  apply (pow_le_pow_right₀ xx a).trans
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) gg _

theorem strict_mark (x : 0< X) (s : |coeff A 0|^2*K<(X:ℤ)) (e : B=X^592510)
    (hu : u<592510) : |coeff A 0|^2*(K*(X:ℤ)^u)<(B:ℤ) := by
  rw [e,Nat.cast_pow,←mul_assoc]
  apply (mul_lt_mul_of_pos_right s (by positivity : 0<(X:ℤ)^u)).trans_le
  rw [←pow_succ']
  exact pow_le_pow_right₀ (by omega) hu

#print axioms cheap_mark
#print axioms strict_mark

end ThreeCubesResearch.Switch

import Dec31ACOpening

/-! An explicit prime-power interval and the estimate for the mixed modulus. -/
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

theorem next_power (M : ℕ) (a : 1 ≤ M) (hp : p.Prime) :
    ∃ k : ℕ, M < p^k ∧ p^k ≤ M*p := by
  have ex : ∃ k : ℕ, M < p^k := ⟨M,Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases e : Nat.find ex with
  | zero => rw [pow_zero];exact one_le_mul_of_one_le_of_one_le a hp.one_le
  | succ k =>
    have u : p^k ≤ M := by
      by_contra! w
      have := Nat.find_min' ex w
      omega
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ u

theorem challenge_power (r : 16 ≤ R) (hp : p.Prime) (l : (p:ℤ) ≤ R^300) :
    ∃ k : ℕ, R^20000 < ((p^k:ℕ):ℤ) ∧ ((p^k:ℕ):ℤ) ≤ R^20300 := by
  have t : 1 ≤ R^20000 := one_le_pow₀ (by omega)
  obtain ⟨k,u,v⟩ := next_power (R^20000).toNat (by omega) hp
  have x : ((p^k:ℕ):ℤ) ≤ R^20000*p := by
    simpa only [Nat.cast_mul,Int.toNat_of_nonneg (by omega : 0 ≤ R^20000)] using Int.ofNat_le.mpr v
  refine ⟨k,by omega,x.trans ?_⟩
  rw [show (20300:ℕ)=20000+300 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_left l (by omega)

theorem add_one (p : 0 ≤ x) (e : x^3 < y) : (1+x)^3 ≤ 8*y := by
  by_cases h : x = 0
  · subst x;norm_num at *;omega
  calc
    _ ≤ (2*x)^3 := pow_le_pow_left₀ (by omega) (by omega) _
    _ ≤ 8*y := by rw [mul_pow];exact mul_le_mul_of_nonneg_left e.le (by decide)

theorem bridge_size (r : 16 ≤ R) (l : R^50303 < (s:ℤ)) (d : (q:ℤ) ≤ R^20300)
    (f : sz Y^3 < ((q*s:ℕ):ℤ)^4) : 9*R^900*(1+sz Y) < (s:ℤ)^2 := by
  have h := sz_nonneg Y
  have p : 0 < (s:ℤ) := lt_of_le_of_lt (by positivity) l
  have e : 1 ≤ R := by omega
  have c : 5832 ≤ R^4 := le_trans (by decide : (5832:ℤ) ≤ 16^4)
    (pow_le_pow_left₀ (by decide) r _)
  have v : 5832*R^2700*(q:ℤ)^4 ≤ (R^50303)^2 := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_right c (pow_nonneg (by omega : 0 ≤ R) 2700))
      (pow_le_pow_left₀ (by positivity) d 4) (by positivity) (by positivity)).trans
    rw [←pow_add,←pow_mul,←pow_add,←pow_mul]
    exact pow_le_pow_right₀ e (by decide)
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ (0:ℕ))).mp
  rw [mul_pow]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_one h f)
    (by positivity : 0 ≤ (9*R^900)^3))
  rw [Nat.cast_mul,mul_pow (q:ℤ),mul_pow (9:ℤ),←pow_mul]
  convert mul_lt_mul_of_pos_right
    (v.trans_lt (pow_lt_pow_left₀ l (by positivity) (by decide : (2:ℕ)≠0))) (pow_pos p 4) using 1 <;>
    ring
#print axioms challenge_power
#print axioms bridge_size

end
end ThreeCubesResearch.AC

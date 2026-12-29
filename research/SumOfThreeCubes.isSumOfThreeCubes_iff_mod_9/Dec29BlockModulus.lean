import Mathlib

/-! A divisibility chain giving individual primes arbitrarily late periods of high precision. -/
namespace ThreeCubesResearch.Block

/-- Indices from 2^r to 2^(r+1)-1 are assigned 1+v₂(r). -/
def target (j : ℕ) := padicValNat 2 (Nat.log 2 j)+1

def piece : ℕ → ℕ
  | 0 => 1
  | j+1 => if piece j * target j ≤ 2^(j+1) then piece j * target j else piece j

def mult (j : ℕ) := if piece j * target j ≤ 2^(j+1) then target j else 1

def modulus (j : ℕ) := 2^j*piece j

theorem target_le (j : ℕ) : target j ≤ j+1 := by
  unfold target
  by_cases h : Nat.log 2 j=0
  · simp [h]
  have d : 2^padicValNat 2 (Nat.log 2 j) ∣ Nat.log 2 j := pow_padicValNat_dvd
  exact (Nat.lt_two_pow_self.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero h) d)).trans_le
    ((Nat.log_le_self _ _).trans (Nat.le_succ _))

theorem factor (j : ℕ) : piece (j+1)=piece j * mult j := by
  rw [piece,mult]
  split <;> simp

theorem bounds (j : ℕ) : 1≤ mult j ∧ mult j≤ j+1 := by
  unfold mult
  split
  · exact ⟨Nat.succ_pos _,target_le _⟩
  · omega

theorem piece_pos (j : ℕ) : 0< piece j := by
  induction j with
  | zero => exact Nat.one_pos
  | succ j ih => rw [factor];exact Nat.mul_pos ih (bounds _).1

theorem piece_upper (j : ℕ) : piece j≤2^j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [piece]
    split
    · assumption
    · exact ih.trans (pow_le_pow_right₀ (by decide) (Nat.le_succ _))

theorem dyadic (j : ℕ) : 2^j∣modulus j := dvd_mul_right _ _

theorem upper (j : ℕ) : modulus j≤2^(2*j) := by
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul_left _ (piece_upper _)

theorem modulus_pos (j : ℕ) : 0< modulus j := Nat.mul_pos (by positivity) (piece_pos _)

theorem next (j : ℕ) : modulus (j+1)=modulus j*(2*mult j) := by
  unfold modulus
  rw [factor,pow_succ]
  ring

#print axioms target_le
#print axioms upper
#print axioms next

end ThreeCubesResearch.Block

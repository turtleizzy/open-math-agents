import Dec29StationaryBinary

/-! Finite choices of two nonzero coordinates for all other admissible residues, after scaling. -/
namespace ThreeCubesResearch.Stationary

def Seed (n : ℤ) : Prop :=
  ∃ E U m b g d L : ℤ, ∃ l : ℕ,
    n = E*m ∧ (9:ℤ) ∣ m-U ∧
    (1+b^3=E*U ∧ (U:ZMod 3) ≠ 0 ∧ (d:ZMod 3) ≠ 0 ∧ g ∣ 3 ∧ b = g*d ∧
      (3:ℤ)^l = 3*L ∧ E*(3*g)*L=729 ∧ 0 < b ∧ b ≤ 107 ∧ 0 < L ∧ L ≤ 243 ∧ b^2*L ≤ 34347)

def Chosen (n : ℤ) := n % 9 = 1 ∨
  n % 9 = 2 ∨
  n % 81 = 9 ∨
  n % 81 = 18 ∨
  n % 81 = 36 ∨
  n % 243 = 27 ∨
  n % 243 = 54 ∨
  n % 243 = 108 ∨
  n % 729 = 81 ∨
  n % 729 = 162 ∨
  n % 729 = 324

theorem seed {n : ℤ} (h : Chosen n) : Seed n := by
  unfold Chosen at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨1,28,n/1,3,3,1,81,5,by omega,by omega,by decide⟩
  · exact ⟨1,2,n/1,1,1,1,243,6,by omega,by omega,by decide⟩
  · exact ⟨9,1,n/9,2,1,2,27,4,by omega,by omega,by decide⟩
  · exact ⟨9,1352,n/9,23,1,23,27,4,by omega,by omega,by decide⟩
  · exact ⟨9,148,n/9,11,1,11,27,4,by omega,by omega,by decide⟩
  · exact ⟨27,19,n/27,8,1,8,9,3,by omega,by omega,by decide⟩
  · exact ⟨27,182,n/27,17,1,17,9,3,by omega,by omega,by decide⟩
  · exact ⟨27,1588,n/27,35,1,35,9,3,by omega,by omega,by decide⟩
  · exact ⟨81,217,n/81,26,1,26,3,2,by omega,by omega,by decide⟩
  · exact ⟨81,1838,n/81,53,1,53,3,2,by omega,by omega,by decide⟩
  · exact ⟨81,15124,n/81,107,1,107,3,2,by omega,by omega,by decide⟩

theorem select {n : ℤ}
    (h : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 7 ∨ n % 9 = 8) :
    Seed n ∨ Seed (-n) ∨ (243:ℤ) ∣ n := by
  have hc : Chosen n ∨ Chosen (-n) ∨ (243:ℤ) ∣ n := by
    unfold Chosen
    omega
  exact hc.imp seed (Or.imp_left seed)

#print axioms seed
#print axioms select

end ThreeCubesResearch.Stationary

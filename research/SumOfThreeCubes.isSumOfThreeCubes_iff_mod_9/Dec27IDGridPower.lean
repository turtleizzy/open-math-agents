import Dec27IDGridPair

/-! The exponents controlling a single final lift after the quartic pair. -/
namespace ThreeCubesResearch.CubeFactor.Grid.Pair

variable {p P d n x : ℤ}

theorem balance (hp : 1<p) (hd : 0<d) :
    ∃ k : ℕ, 0<k ∧ d^31≤(p^k)^207 ∧ (p^k)^207≤p^207*d^31 := by
  obtain ⟨a,ha,hb⟩ := exists_nat_pow_near
    (one_le_pow₀ (by omega : 1≤d) (n:=31))
    (one_lt_pow₀ hp (by decide : 207≠(0:ℕ)))
  refine ⟨a+1,by omega,?_,?_⟩
  · rw [← pow_mul,Nat.mul_comm (a+1) 207,pow_mul]
    exact hb.le
  calc
    _ = p^207*(p^207)^a := by
      rw [pow_succ p a,mul_pow,← pow_mul,Nat.mul_comm a 207,pow_mul,mul_comm]
    _ ≤ p^207*d^31 := by gcongr

theorem density (hd : 0<d)
    (lo : d^31 ≤ P^207) (hi : P^207 ≤ p^207*d^31) :
    d^652 ≤ (d^3*P)^207 ∧ (d^3*P)^207 ≤ p^207*d^652 := by
  rw [mul_pow,←pow_mul]
  constructor
  · calc
      _ = d^(3*207)*(d^31) := by rw [←pow_add]
      _ ≤ _ := by gcongr
  · calc
      _ ≤ d^(3*207)*(p^207*d^31) := by gcongr
      _ = p^207*d^652 := by rw [mul_left_comm,←pow_add]

theorem width (hd : 0<d) (hP : 0<P)
    (hi : P^207 ≤ p^207*d^31) :
    (d*P)^326 ≤ p^207*(d^3*P)^119 := by
  calc
    _ = P^207*(d^326*P^119) := by rw [mul_pow,mul_left_comm,←pow_add]
    _ ≤ (p^207*d^31)*(d^326*P^119) := by gcongr
    _ = p^207*(d^3*P)^119 := by
      rw [mul_assoc,←mul_assoc (d^_),←pow_add,mul_pow,←pow_mul]

theorem fixed_width (hn : n≠0) (hd : 0<d) (hP : 0<P)
    (lo : d^31 ≤ P^207) (hx : |x|^207 ≤ constant n*d^238) :
    |x| ≤ constant n*(d*P) := by
  have hb := constant_one hn
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 207≠0)).mp
  calc
    _ ≤ constant n*(d^207*d^31) := by rw [← pow_add]; exact hx
    _ ≤ constant n^207*(d^207*P^207) := by
      gcongr
      exact le_self_pow₀ hb (by decide)
    _ = (constant n*(d*P))^207 := by rw [mul_pow,mul_pow d]

#print axioms balance
#print axioms density
#print axioms width
#print axioms fixed_width

end ThreeCubesResearch.CubeFactor.Grid.Pair

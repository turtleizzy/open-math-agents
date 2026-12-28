import Dec28CubeFamily

/-! Balancing the large cube divisor with the two remaining short lifts. -/
namespace ThreeCubesResearch.CubeFactor.Grid

variable {p d P x n : ℤ}

theorem balance (hp : 1<p) (hd : 0<d) :
    ∃ k : ℕ, 0<k ∧ d^62≤(p^k)^171 ∧ (p^k)^171≤p^171*d^62 := by
  obtain ⟨a,ha,hb⟩ := exists_nat_pow_near
    (one_le_pow₀ (by omega : 1≤d) (n:=62))
    (one_lt_pow₀ hp (by decide : 171≠(0:ℕ)))
  refine ⟨a+1,by omega,?_,?_⟩
  · rw [← pow_mul,Nat.mul_comm (a+1) 171,pow_mul]
    exact hb.le
  calc
    _ = p^171*(p^171)^a := by
      rw [pow_succ p a,mul_pow,← pow_mul,Nat.mul_comm a 171,pow_mul,mul_comm]
    _ ≤ p^171*d^62 := by gcongr

theorem density (hd : 0<d) (hP : 0<P)
    (lo : d^62 ≤ P^171) (hi : P^171 ≤ p^171*d^62) :
    d^823 ≤ (d^3*P^5)^171 ∧ (d^3*P^5)^171 ≤ p^855*d^823 := by
  have h : (d^3*P^5)^171=d^513*(P^171)^5 := by
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
  rw [h]
  constructor
  · calc
      _ = d^513*(d^62)^5 := by rw [← pow_mul,← pow_add]
      _ ≤ d^513*(P^171)^5 := by gcongr
  · calc
      _ ≤ d^513*(p^171*d^62)^5 := by gcongr
      _ = p^855*d^823 := by
        rw [mul_pow,← pow_mul,← pow_mul,mul_left_comm,← pow_add]

theorem width (hd : 0<d) (hP : 0<P)
    (hi : P^171 ≤ p^171*d^62) :
    (d*P^3)^823 ≤ p^684*(d^3*P^5)^357 := by
  calc
    _ = (P^171)^4*(d^823*P^1785) := by
      rw [mul_pow,← pow_mul,← pow_mul,mul_left_comm,← pow_add]
    _ ≤ (p^171*d^62)^4*(d^823*P^1785) := by gcongr
    _ = p^684*(d^3*P^5)^357 := by
      rw [mul_pow,← pow_mul,← pow_mul,mul_assoc,← mul_assoc (d^_),
          ← pow_add,mul_pow,← pow_mul,← pow_mul]

theorem bound_one (hn : n≠0) : 1 ≤ bound n := by
  have := scale_pos
  have he : 0<bound n := by unfold bound;positivity
  omega

theorem first_width (hn : n≠0) (hd : 0<d) (hP : 0<P)
    (lo : d^62 ≤ P^171) (hx : |x|^57 ≤ bound n*d^119) :
    |x| ≤ bound n*(d*P^3) := by
  have hb := bound_one hn
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 57≠0)).mp
  calc
    _ ≤ bound n*(d^57*d^62) := by rw [← pow_add]; exact hx
    _ ≤ bound n^57*(d^57*P^171) := by
      gcongr
      exact le_self_pow₀ hb (by decide)
    _ = (bound n*(d*P^3))^57 := by rw [mul_pow,mul_pow d,← pow_mul]

#print axioms balance
#print axioms density
#print axioms width
#print axioms first_width

end ThreeCubesResearch.CubeFactor.Grid

import Dec30VTDiverges

/-! A fixed noncube cannot be a cube at all prime divisors of a typical translate. -/
noncomputable section
namespace ThreeCubesResearch.VT.Ban

open CubeDetect Finset Filter Topology Bridge.Reflect
open scoped Classical

set_option maxHeartbeats 2000000

variable {m : ℤ} {P : ℕ → Prop}

theorem shift {Q : ℕ → Prop} {k : ℕ} (u : ∀ n : ℕ, P n → Q (n+k)) (N : ℕ) :
    (bin P N).card≤(bin Q (N+k)).card := by
  refine card_le_card_of_injOn (fun n => n+k) ?_ ?_
  · intro n g
    obtain ⟨x,q⟩ := mem_filter.mp g
    have a : 1≤n ∧ n≤N := mem_Icc.mp x
    have l : 1≤n+k ∧ n+k≤N+k := by omega
    exact mem_filter.mpr ⟨mem_Icc.mpr l,u n q⟩
  intro n _ a _ e
  exact Nat.add_right_cancel e

theorem offset (a : ℤ) (v : Noncube m)
    (z : ∀ n : ℕ, P n → pass m ((n:ℤ)+a)) : Tendsto (freq P) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε h
  obtain ⟨M,i,b,t⟩ := modulus v (show 0<ε/4 by positivity)
  let k := (a%M).toNat
  have f : (k:ℤ)=a%M := Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
  have u (n : ℕ) (g : P n) : M.Coprime (n+k) := by
    have y : IsCoprime (M:ℤ) ((n:ℤ)+a) := Int.isCoprime_iff_nat_coprime.mpr
      (by simpa using t _ (z n g))
    have d : IsCoprime (M:ℤ) ((n+k:ℕ):ℤ) := by
      rw [Nat.cast_add,f,Int.emod_def,←add_sub_assoc,sub_eq_add_neg,←mul_neg]
      exact y.add_mul_left_right _
    simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp d
  filter_upwards [eventually_ge_atTop (M+k)] with N j
  have l : (0:ℝ)<N := by exact_mod_cast (show (0:ℕ)<N by omega)
  have y := shift (Q:=M.Coprime) u N
  have c : (M:ℝ)*(((N+k)/M+1:ℕ):ℝ)≤3*N := by
    exact_mod_cast (show M*((N+k)/M+1)≤3*N by
      have := Nat.mul_div_le (N+k) M
      rw [mul_add,mul_one]
      omega)
  have d : ((bin P N).card:ℝ)≤ (M.totient:ℝ)*(((N+k)/M+1:ℕ):ℝ) := by
    exact_mod_cast y.trans (count i (fun n (s : M.Coprime n) => s) (N+k))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (freq_nonneg _ _),freq,div_lt_iff₀ l]
  apply lt_of_le_of_lt (d.trans (mul_le_mul_of_nonneg_right b (by positivity)))
  rw [mul_assoc]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left c (by positivity))
  nlinarith [mul_pos h l]

#print axioms offset

end ThreeCubesResearch.VT.Ban
end

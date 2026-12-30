import Dec30NXCollapse

/-! Pair sums on the rational root branch are bounded whenever a fixed multiple of the absolute difference dominates the square of the sum. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Root

def Supports (x y z : ℤ) : Prop :=
  ∃ L : ℚ, ((y+z:ℤ):ℚ)*L^3+9*x*L+9*((y-z:ℤ):ℚ)=0

theorem Supports.row {n x y z : ℤ} (h : Supports x y z)
    (he : x^3+y^3+z^3=n) (hc : 0<y+z) :
    ∃ r B, Row n x (y+z) (y-z) r B := by
  obtain ⟨L,hl⟩ := h
  have hp := L.den_pos
  refine ⟨L.num,L.den,of_triple he hc (by positivity) ?_ ?_⟩
  · apply IsCoprime.symm
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact L.reduced
  rw [←L.num_div_den] at hl
  field_simp at hl
  have q : ((y+z:ℤ):ℚ)*(L.num:ℚ)^3+9*x*L.num*(L.den:ℚ)^2+
      9*((y-z:ℤ):ℚ)*(L.den:ℚ)^3=0 := by linear_combination hl
  exact_mod_cast q

theorem row_bound {n R : ℤ} (hn : ∀ a : ℤ, n≠a^3) (hr : 1≤R) :
    ∃ M : ℤ, ∀ x c A r B, Row n x c A r B → c^2≤R*|A| → c≤M := by
  obtain ⟨M,hM⟩ := Trace.capped (n:=n) (by simpa using hn 0) (2+4*R)
  refine ⟨max M (4*|n|+32*R^4),?_⟩
  intro x c A r B h sz
  by_cases hc : 4*|n|+32*R^4<c
  · obtain ⟨Z,t,m₀,q,ht,hz⟩ := h.bounded hn hr hc sz
    exact le_max_of_le_left (hM c Z t m₀ q ht hz)
  exact le_max_of_le_right (le_of_not_gt hc)

theorem pair_sum_bound {n : ℤ} (hn : ∀ a : ℤ, n≠a^3) (R : ℝ) :
    ∃ M : ℤ, ∀ x y z : ℤ, x^3+y^3+z^3=n → 0<y+z → Supports x y z →
    (((y+z:ℤ):ℝ)^2 ≤ R*|((y-z:ℤ):ℝ)|) → y+z≤M := by
  obtain ⟨K,hK⟩ := exists_int_gt (max R 0)
  have hk : 1≤K := by
    have kp : (0:ℝ)<K := lt_of_le_of_lt (le_max_right _ _) hK
    have : 0<K := by exact_mod_cast kp
    omega
  obtain ⟨M,hM⟩ := row_bound hn hk
  refine ⟨M,?_⟩
  intro x y z h hc hs sz
  obtain ⟨r,B,hr⟩ := hs.row h hc
  refine hM x _ _ r B hr ?_
  have v := sz.trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans hK.le) (abs_nonneg _))
  exact_mod_cast v

#print axioms Supports.row
#print axioms row_bound
#print axioms pair_sum_bound
end Root

end ThreeCubesResearch.NX

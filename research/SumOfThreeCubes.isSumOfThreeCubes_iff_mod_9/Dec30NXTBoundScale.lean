import Dec30NXTBound

/-! Translate the Pell growth estimate to the original coordinate. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {n u v c C K : ℤ}

theorem cmpX (hl : 0<ell u v) (n c : ℤ) :
    ell u v * |c| ≤ |X n u v c| + |v^3*n| ∧
    |X n u v c| ≤ ell u v * |c| + |v^3*n| := by
  have t := abs_add_le (X n u v c) (v^3*n)
  rw [show X n u v c+v^3*n=ell u v*c by unfold X;ring,abs_mul,
    abs_of_pos hl] at t
  have s := abs_sub (ell u v*c) (v^3*n)
  rw [abs_mul (ell u v),abs_of_pos hl] at s
  exact ⟨t,s⟩

theorem size_control (hl : 0<ell u v) (hk : 0<K) (hc : c≠0)
    (hi : |X n u v c|+2*|v^3*n| < |X n u v C|)
    (lo : |X n u v C| ≤ K*(|X n u v c|+1)) :
    |c| < |C| ∧ |C| ≤ (K*(ell u v+|v^3*n|+1)+|v^3*n|) * |c| := by
  obtain ⟨l,r⟩ := cmpX hl n c
  obtain ⟨i,j⟩ := cmpX hl n C
  have c1 : 1≤ |c| := by have := abs_pos.mpr hc;omega
  have h := le_mul_of_one_le_right (abs_nonneg (v^3*n)) c1
  constructor
  · apply lt_of_mul_lt_mul_left _ hl.le
    linarith only [hi,l,j]
  have w : |X n u v c|+1 ≤ (ell u v+|v^3*n|+1) * |c| := by
    linarith only [c1,h,r]
  have q := le_mul_of_one_le_left (abs_nonneg C) (show 1≤ell u v by omega)
  linarith only [q,i,lo,h,mul_le_mul_of_nonneg_left w hk.le]

#print axioms size_control
end Toric

end ThreeCubesResearch.NX

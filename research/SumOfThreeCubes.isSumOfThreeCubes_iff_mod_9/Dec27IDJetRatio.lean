import Dec27IDJetFactor

/-! Uniform gain in the degree ratio of a cube divisor.  The coordinate
    has degree 3 deg(V) + 1 and the divisor has degree 3 deg(D). -/

open Polynomial

namespace ThreeCubesResearch.IDJetGrow

theorem improve {V D : ℚ[X]} (hv : V ≠ 0) (hd : D^3 ∣ 1-X*V^3) :
    ∃ V' D' : ℚ[X], V' ≠ 0 ∧ D'^3 ∣ 1-X*V'^3 ∧
      (10*D.natDegree+1)*(3*V'.natDegree+1) ≤
        10*D'.natDegree*(3*V.natDegree+1) := by
  obtain ⟨H,h₀,hh,hs,ht⟩ := factor hv hd
  obtain ⟨Q,V',D',_,hd',_,_,he,hf,hg⟩ :=
    transfer hv ht h₀ hh hs 1 one_ne_zero
  have h : 3*Q.natDegree+1 ≤ 10*H.natDegree := by omega
  refine ⟨V',D', ?_, hd', ?_⟩
  · intro h'
    rw [h',natDegree_zero] at he
    have hx : 3*V.natDegree+1 ≤ 1 := by
      apply le_trans (Nat.le_mul_of_pos_right (3*V.natDegree+1)
        (show 0 < 3*Q.natDegree+1 by omega))
      omega
    have hy : 3*Q.natDegree+1 ≤ 1 := by
      apply le_trans (Nat.le_mul_of_pos_left (3*Q.natDegree+1)
        (show 0 < 3*V.natDegree+1 by omega))
      omega
    rw [h',zero_pow (by decide : 3 ≠ 0),mul_zero,sub_zero] at hd'
    have huz := natDegree_le_of_dvd hd' one_ne_zero
    rw [natDegree_pow,natDegree_one,hf] at huz
    omega
  · rw [he,hf]
    nlinarith [Nat.mul_le_mul_right (3*V.natDegree+1) h]

theorem improve_second {V D : ℚ[X]} (hv : V.natDegree = 79) (hd : D.natDegree = 38)
    (h : D^3 ∣ 1-X*V^3) :
    ∃ V' D' : ℚ[X], V' ≠ 0 ∧ D'^3 ∣ 1-X*V'^3 ∧
      1143*(3*V'.natDegree+1) ≤ 2380*(3*D'.natDegree) := by
  obtain ⟨V',D',h₁,h₂,h₃⟩ := improve (V := V) (by intro he; simp [he] at hv) h
  rw [hv,hd] at h₃
  exact ⟨V',D',h₁,h₂,by omega⟩

#print axioms improve
#print axioms improve_second
end ThreeCubesResearch.IDJetGrow

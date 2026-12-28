import Dec27IDSecantFamily

/-! The two rational points have no further cancellation in their
ordinates. A numerical example has a squarefree level. -/
namespace ThreeCubesResearch.ID.Secant

variable {a c d V n : ℤ}

private theorem cofactor {m A B d k : ℤ} (hm : Odd m) (ha : IsCoprime A m)
    (he : 4*A^3-d*B^2=m*k) : IsCoprime B m := by
  have hc : IsCoprime (4*A^3) m :=
    ((show IsCoprime (2^2:ℤ) m from (odd_coprime hm).symm.pow_left).mul_left ha.pow_left)
  obtain ⟨x,y,hx⟩ := hc
  exact ⟨x*d*B,y+x*k,by linear_combination hx-x*he⟩

theorem Family.full (h : Family a c d V n) (ho : Odd (a*c)) :
    ∃ A B C D : ℤ, 4*A^3-d*B^2=27*a^6*(4*n+d^3) ∧
      4*C^3-3*d*D^2=c^6*(4*n+d^3) ∧ A*c^2-3*C*a^2= -2 ∧
      IsCoprime A (3*a^2) ∧ IsCoprime C (c^2) ∧
      IsCoprime B (9*a^3) ∧ IsCoprime D (c^3) := by
  obtain ⟨A,B,C,D,h₁,h₂,hg,hA,hC,-⟩ := h.points
  have ha : Odd a := odd_factor (by rw [mul_comm];exact ho : Odd (c*a))
  have hc : Odd c := odd_factor ho
  have hu : IsCoprime A (9*a^3) := (show IsCoprime A ((3*a^2)^2) from
    hA.pow_right).of_isCoprime_of_dvd_right ⟨a,by ring⟩
  have hv : IsCoprime C (c^3) := (show IsCoprime C ((c^2)^2) from
    hC.pow_right).of_isCoprime_of_dvd_right ⟨c,by ring⟩
  refine ⟨A,B,C,D,h₁,h₂,hg,hA,hC,?_,?_⟩
  · exact cofactor ((show Odd (9:ℤ) from ⟨4,rfl⟩).mul ha.pow) hu
      (d:=d) (k:=3*a^3*(4*n+d^3)) (by linear_combination h₁)
  · exact cofactor hc.pow hv (d:=3*d) (k:=c^3*(4*n+d^3)) (by linear_combination h₂)

theorem example_points :
    ∃ x y z : ℤ, x^3+y^3+z^3= -1084808598 ∧ x+y= -1627 := by
  apply prime_gap (a:=1) (c:=5) (A:= -275) (B:=697) (C:= -2291) (D:=9681)
  · decide
  · exact Int.odd_iff.mpr (by decide)
  · exact Int.odd_iff.mpr (by decide)
  · exact ⟨2,-1,by decide⟩
  · decide
  · decide
  · exact Int.prime_iff_natAbs_prime.mpr (by decide)
  · exact ⟨12202,1,by decide⟩

#print axioms Family.full
#print axioms example_points

end ThreeCubesResearch.ID.Secant

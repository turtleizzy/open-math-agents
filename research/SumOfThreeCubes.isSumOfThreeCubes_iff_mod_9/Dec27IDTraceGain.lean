import Dec27IDTraceUpper

/-! An arbitrary positive integral ratio of the quadratic norms forces
    the common total to be large as an input denominator grows. -/
namespace ThreeCubesResearch.IDTraceNorm

variable {x y z n S h B u v w : ℤ}

theorem transfer (s : Source x y z n S h) (sum : u+v+w=S)
    (f : F u v w=n) (hc : ∀ a : ℤ, a^3≠n) (hne : S^3≠9*n)
    (hb : 0<B) (e : B*Q x y z = h^2*Q u v w) :
    h^2∣3*B ∧ h^2 ≤ 3*B ∧
    B ≤ 32*(9*|n|+2)*(24*|S|+9*|n|) := by
  have hd := s.factor e
  have hpos := s.pos
  refine ⟨hd, Int.le_of_dvd (by positivity) hd, ?_⟩
  have g := mul_le_mul_of_nonneg_left (s.lower hne) hb.le
  rw [show B*(32*(9*|n|+2)*Q x y z)=32*(9*|n|+2)*(B*Q x y z) by ring,
      e] at g
  have u₁ := upper sum f hc
  have c : 24*|S|^3+9*|n| ≤ (24*|S|+9*|n|)*(|S|+1)^2 := by
    have t : 0 ≤ 24*|S| * (2*|S|+1) + 9*|n| * |S| * (|S|+2) := by positivity
    linear_combination t
  apply le_of_mul_le_mul_right _ (by positivity : 0<h^2*(|S|+1)^2)
  apply g.trans
  linear_combination 32*(9*|n|+2)*h^2*(u₁+c)

#print axioms transfer
end ThreeCubesResearch.IDTraceNorm

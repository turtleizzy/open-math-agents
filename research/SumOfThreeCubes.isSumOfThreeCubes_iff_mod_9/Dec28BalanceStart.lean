import Dec28BalancePrepare

/-! An oriented starting point at every nonzero integer level. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid CRSplit

theorem oriented_start {n : ℤ} (ne : n≠0) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ Prepared (s*n) := by
  obtain ⟨s,z,sg,big,_,_,cp,_,sp⟩ := Whole.wholly_split n 3 (80*(|n| +2))
  have e : (s*z)^3-s*n=s*(z^3-n) := by rcases sg with rfl|rfl <;> ring
  refine ⟨s,sg,prepare (k:=s*z) ?_ ?_ ?_⟩
  · have u : |s*n| =|n| := by rcases sg with rfl|rfl <;> simp
    rwa [u]
  · intro p pp d
    rw [e] at d
    have nd : ¬(p:ℤ)∣s := by
      rcases sg with rfl|rfl
      · exact fun x => pp.not_dvd_one (by exact_mod_cast x)
      exact fun x => pp.not_dvd_one (by exact_mod_cast dvd_neg.mp x)
    exact (sp p pp (((Nat.prime_iff_prime_int.mp pp).dvd_or_dvd d).resolve_left nd)).2
  · have g : IsCoprime (z^3-n) z := by
      obtain ⟨u,v,q⟩ := cp ne
      exact ⟨-v,u+v*z^2,by linear_combination q⟩
    rw [e]
    rcases sg with rfl|rfl
    · simpa using g
    simpa only [neg_one_mul] using g.neg_left.neg_right

theorem W_square {n C D : ℤ} {U : Vec ℤ} (h : Data n C D U) :
    W n C D=(N n U)^2 := by
  rw [sq,←NormGrid.norm_mul,h.square]
  unfold W N
  ring

#print axioms oriented_start
#print axioms W_square

end ThreeCubesResearch.CubicBalance

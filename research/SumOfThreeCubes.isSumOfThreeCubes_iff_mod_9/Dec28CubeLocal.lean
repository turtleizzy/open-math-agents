import Dec28CubeResidue
import ResidualPadic

/-! A local pair at every prime from the residue tests at three and seven. -/
namespace ThreeCubesResearch.CubeFactor

open ResidualPadic

private theorem third (r : ℤ) (h : (r:ZMod 9)=1) :
    ∃ z : ℤ_[3], z^3=r := by
  have hh : (1:ℤ) ≡ r [ZMOD 9] :=
    (ZMod.intCast_eq_intCast_iff 1 r 9).mp (by simpa using h.symm)
  obtain ⟨v,hv⟩ := hh.dvd
  apply PairSumFibers.three_lift r (1+3*v) (by omega)
  refine ⟨v^2+v^3,?_⟩
  linear_combination -hv

private theorem local3 (r : ℤ) (h : Good9 r) :
    ∃ x y : ℤ_[3], x^3+y^3=r := by
  have k : ∀ a : ZMod 9, Good9 a →
      ∃ b : ZMod 9, a-b^3=1 ∨ b^3-a=1 := by decide
  obtain ⟨b,hb⟩ := k r h
  let t : ℤ := b.val
  have ht : (t:ZMod 9)=b := by simp [t]
  rcases hb with h1|h1
  · obtain ⟨z,hz⟩ := third (r-t^3) (by simpa [ht] using h1)
    refine ⟨t,z,?_⟩
    rw [hz]
    push_cast
    ring
  · obtain ⟨z,hz⟩ := third (t^3-r) (by simpa [ht] using h1)
    refine ⟨t,-z,?_⟩
    rw [Odd.neg_pow (by decide : Odd 3),hz]
    push_cast
    ring

/-- A residual meets all integral local conditions for two cubes. -/
def LocalPair (r : ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ y z : ℤ_[p], y^3+z^3=r

theorem local_pair {r : ℤ} (h9 : Good9 r) (h7 : Good7 r) : LocalPair r := by
  intro p inst
  by_cases p3 : p=3
  · subst p
    exact local3 r h9
  suffices ok : Smooth 1 r p by simpa using ResidualPadic.lift ok
  by_cases p2 : p=2
  · subst p
    clear inst
    exact (by decide : ∀ k : ZMod 2, ∃ a b : ZMod 2,
      a^3+((1:ℤ):ZMod 2)*b^3=k ∧ (3*a^2≠0 ∨ 3*((1:ℤ):ZMod 2)*b^2≠0)) r
  by_cases p5 : p=5
  · subst p
    clear inst
    exact (by decide : ∀ k : ZMod 5, ∃ a b : ZMod 5,
      a^3+((1:ℤ):ZMod 5)*b^3=k ∧ (3*a^2≠0 ∨ 3*((1:ℤ):ZMod 5)*b^2≠0)) r
  by_cases p7 : p=7
  · subst p
    clear inst
    exact (by decide : ∀ k : ZMod 7, Good7 k → ∃ a b : ZMod 7,
      a^3+((1:ℤ):ZMod 7)*b^3=k ∧ (3*a^2≠0 ∨ 3*((1:ℤ):ZMod 7)*b^2≠0)) r h7
  by_cases zero : (r:ZMod p)=0
  · refine ⟨1,-1,by rw [zero]; push_cast; ring,Or.inl ?_⟩
    simpa using prime_ne_zero (p:=p) (by decide : Nat.Prime 3) p3
  apply regular _ (by simp) zero
  have pp : p.Prime := inst.out
  by_contra! small
  interval_cases p <;> contradiction

#print axioms local_pair

end ThreeCubesResearch.CubeFactor

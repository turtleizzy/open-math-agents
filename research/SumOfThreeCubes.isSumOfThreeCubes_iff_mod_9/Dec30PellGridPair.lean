import Dec30PellGridCoordinates

/-! The two cubic tests in the split parameter are sufficient for all three entries. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

namespace Seed.Split
variable {p : ℕ} [Fact p.Prime] {s : Seed n P} {r : ZMod p} (g : s.Split p r)

def Pair (t : ℤ) (z : ZMod p) : Prop :=
  ∃ a b : ZMod p, a≠0 ∧ b≠0 ∧ g.x*z-g.y=a^3*(z-1) ∧
    t*g.part z*(z-1)^2=b^3

variable {g} {t : ℤ} {k : ℕ}

theorem Pair.hit (h : g.Pair t (g.arg k)) : s.Hit p t k := by
  obtain ⟨u,v,un,vn,i,j⟩ := h
  intro a b c d e x y
  obtain ⟨a0,b0,c0⟩ := g.coordinates e x y
  have wn := g.wn
  refine ⟨⟨v*u^2,by positivity,?_⟩,⟨v*g.w,by positivity,?_⟩,⟨v*u,by positivity,?_⟩⟩
  · rw [Int.cast_mul,a0,i,mul_pow v,← j];ring
  · rw [Int.cast_mul,b0,g.pr,mul_pow,← j];ring
  rw [Int.cast_mul,c0,i,mul_pow,← j];ring

theorem pair_of_coset {M : ℕ} {z : ZMod p} (h : g.Pair t z)
    (he : ∃ j : ℕ, z=(s.lambda r^M)^j*g.start) :
    ∃ j : ℕ, s.Hit p t (M*j) := by
  obtain ⟨j,rfl⟩ := he
  rw [← pow_mul] at h
  exact ⟨j,h.hit⟩

#print axioms Pair.hit
#print axioms pair_of_coset
end Seed.Split

end ThreeCubesResearch.PellGrid

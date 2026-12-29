import Dec29StridePolar

/-! A single tail works for the tangent equations at all primes simultaneously. -/
namespace ThreeCubesResearch.Stride

variable {s : Path} {n : ℤ} {J : ℕ}

def Persistent (s : Path) (n : ℤ) (L : ℕ) : Prop :=
  ∀ i ≥ L, ∀ {p e M : ℕ}, Nat.Prime p → Rate s n p e M →
    ∀ r : ℕ, ∃ B, ∀ k ≥ B, (p:ℤ)^r ∣ polar (s.step i) (s.T k)

theorem Ready.persist (w : Ready s n J) : ∃ L, Persistent s n L := by
  by_cases many : ∀ B, ∃ i ≥ B, ∃ j ≥ B, cross (s.step i) (s.step j)≠0
  · let L := 1000000*J
    refine ⟨L,?_⟩
    intro t ht p e M hp q r
    let K := L+J+M+100*(r+1)*e
    obtain ⟨i,hi,j,ij,near,d⟩ := w.nearby (L:=K) (by unfold K;omega) many
    have il : L ≤ i := by unfold K at hi;omega
    have im : M ≤ i := by unfold K at hi;omega
    have big : 100*(r+1) ≤ i/e := by
      rw [Nat.le_div_iff_mul_le q.pos]
      unfold K at hi
      omega
    exact ⟨j,fun k hk => q.pair hp im ij.le near d big hk
      (w.tail (L:=L) le_rfl i j t il (by omega) ht)⟩
  · push Not at many
    obtain ⟨L,all⟩ := many
    refine ⟨L,?_⟩
    intro t ht p e M hp q r
    obtain ⟨i,hi,d⟩ := w.active (L+M+100*(r+1)*e)
    have big : 100*(r+1) ≤ i/e := by rw [Nat.le_div_iff_mul_le q.pos];omega
    exact ⟨i,fun k hk => q.single hp (by omega) d big hk (all i (by omega) t ht)⟩

#print axioms Ready.persist

end ThreeCubesResearch.Stride

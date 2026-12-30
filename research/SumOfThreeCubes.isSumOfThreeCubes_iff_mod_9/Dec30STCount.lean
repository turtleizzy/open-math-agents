import Dec30STSeparate

/-! Counting points of any prescribed nonzero cubic label by an auxiliary polynomial. -/
namespace ThreeCubesResearch.ST

open Polynomial Finset Function NX.Step

set_option maxHeartbeats 1600000

variable {F : Type*} [Field F] {a b p k t d : ℕ} [CharP F p]

theorem labels (u : 3*k+1=p) (v : a≤ k) (r : t*(a+b+t*d+1)<3*a*b) (q : t≤ p)
    (hp : p.Prime) (f : F[X]) (w : f.natDegree≤ d) (z : F) (j : rootMultiplicity z f=1)
    (ε : F) (s : Finset F)
    (e : ∀ x ∈ s, x^p=x ∧ (f.eval x)^k=ε ∧ f.eval x≠0) :
    s.card * t ≤ a+p*b+2*k*d := by
  obtain ⟨c,h,g⟩ := solution f k ε w r
  have n := nonzero u v j h
  have l : s.card*t ≤ ∑ x ∈ s, rootMultiplicity x (probe p k f c) := by
    rw [show s.card*t=∑ _x ∈ s, t by simp]
    apply Finset.sum_le_sum
    intro x i
    by_cases wt : t=0
    · simp [wt]
    have b' : t-1 < rootMultiplicity x (probe p k f c) := by
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors n
      · intro m y
        obtain ⟨a₀,a₁,a₂⟩ := e x i
        exact vanishes f c a₀ a₁ a₂ (g m (by omega))
      apply mem_nonZeroDivisors_of_ne_zero
      rw [Ne,CharP.cast_eq_zero_iff F p,hp.dvd_factorial]
      omega
    omega
  exact l.trans ((total _ _).trans ((size_bound _ _ _ _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ w) _)))

def Simple (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) : Prop :=
  ∃ z : Closure p, rootMultiplicity z (f.map (emb p))=1

theorem prime_count [hp : Fact p.Prime] (u : 3*k+1=p) (v : a≤ k)
    (r : t*(a+b+t*d+1)<3*a*b) (q : t≤ p)
    (f : (ZMod p)[X]) (w : f.natDegree≤ d) (j : Simple p f)
    (ε : ZMod p) (s : Finset (ZMod p))
    (e : ∀ x ∈ s, (f.eval x)^k=ε ∧ f.eval x≠0) :
    s.card * t ≤ a+p*b+2*k*d := by
  classical
  obtain ⟨z,m⟩ := j
  rw [← Finset.card_image_of_injective s (emb p).injective]
  apply labels u v r q hp.out (f.map (emb p)) (natDegree_map_le.trans w) z m (emb p ε)
  intro y i
  obtain ⟨x,b,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨c,h⟩ := e x b
  rw [eval_map_apply]
  refine ⟨by rw [←map_pow,ZMod.pow_card],by rw [←map_pow,c],?_⟩
  exact fun i => h ((emb p).injective (i.trans (map_zero _).symm))

#print axioms prime_count

end ThreeCubesResearch.ST

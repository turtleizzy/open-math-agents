import Dec30RNSampler
import Dec30RNCover
import Dec30QCDrawIff

/-! Finite data and the target sequence of globally compatible rows. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


variable {C : ℕ → ℝ} {j i : ℕ} {T : ℕ → ℕ → Vec}

def tuned (C : ℕ → ℝ) (T : ℕ → ℕ → Vec) (j q : ℕ) : Prop :=
  ∃ b : ℕ → ℕ, (∀ i ∈ range j, Guard (C (b i)) (2/3) q (T i q)) ∧
    (∑ i ∈ range j, b i) < 4*j

theorem finite_cover (h : ExistsLaw m C L) (hl : 0 < L) (N : ℕ) :
    ∃ T, (∀ i, Prefix m L (T i)) ∧ ∀ j, 0 < j → j ≤ N →
      ∀ q, q ∣ L → q ≤ 2^j → tuned C T j q := by
  obtain ⟨Ω,f,u,T,B,r⟩ := h
  have p (q) (e : q ∈ L.divisors) : 0 < q :=
    Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp e).1 hl
  have t (q) (e : q ∈ L.divisors) : ∑ x, (2:ℝ)^(B x q) ≤ 3*Fintype.card Ω :=
    exp_mean (b:=fun x => B x q) (r.tail q (Nat.mem_divisors.mp e).1)
  obtain ⟨v,ok⟩ := cover (b:=fun q x => B x q) N p t
  refine ⟨fun i => T (v i),fun i => r.coherent _,fun j hj jn q e l =>
    ⟨fun i => B (v i) q,fun i _ => r.good _ q e,?_⟩⟩
  exact ok j hj jn q (Nat.mem_divisors.mpr ⟨e,hl.ne'⟩) l

structure Series (m : ℤ) (C : ℕ → ℝ) (T : ℕ → ℕ → Vec) : Prop where
  pos : ∀ d, 0 < C d
  row : ∀ i, QC.Kit.Row m Set.univ (T i)
  small : ∀ i (q : ℕ), sz (T i q) ≤ (q:ℤ)^2
  hit : ∀ j, 0 < j → ∀ q, 0 < q → q ≤ 2^j → tuned C T j q

#print axioms finite_cover

end
end ThreeCubesResearch.RN

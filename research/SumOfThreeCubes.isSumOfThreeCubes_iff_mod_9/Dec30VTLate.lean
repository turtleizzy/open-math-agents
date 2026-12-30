import Dec30VTFare

/-! Universal sequences, with an explicit inequality on every passing interval. -/
namespace ThreeCubesResearch.VT.Log

open CubeDetect WT Monitor

set_option maxHeartbeats 2100000

variable {f : ℕ → ℕ}

theorem universal (r : Track f) : Universal f := by
  have w : StrictMono f := strictMono_nat_of_lt_succ fun i => (r i).1.2.1
  refine ⟨w,fun i => (r i).1,?_⟩
  intro m z k
  by_contra! y
  let a := k+m.natAbs
  let t := price 1 a (volume m)+1
  have v : Quiet f m a t := by
    intro i _
    obtain ⟨u,h⟩ := y (a+i) (by unfold a;omega)
    have l := w.id_le (a+i+1)
    exact ⟨PellGrid.away z.ne ((show m.natAbs<a+i+1 by unfold a;omega).trans_le l),u,h⟩
  have e := pay r z v 1
  unfold t at e
  omega

def rate (u k H : ℕ) := 3^(overhead u)*(k+1)^(12*u+4)*H^(2*u+1)

theorem monotone_rate {u k R H : ℕ} (e : R≤H) : rate u k R ≤ rate u k H :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)

theorem all_windows (B : ℕ) :
    ∃ f : ℕ → ℕ, f 0=B ∧ Universal f ∧
    ∀ (m : ℤ), Noncube m → ∀ k t : ℕ, Quiet f m k t →
      ∀ u : ℕ, (3^t)^(3*u) ≤ rate u k (volume m) := by
  obtain ⟨f,e,r⟩ := construct B
  exact ⟨f,e,universal r,fun _ z _ _ h => bound r z h⟩

#print axioms universal
#print axioms all_windows

end ThreeCubesResearch.VT.Log

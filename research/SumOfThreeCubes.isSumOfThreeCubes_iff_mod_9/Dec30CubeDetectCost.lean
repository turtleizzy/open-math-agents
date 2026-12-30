import Dec30CubeDetectPartition

/-! Cost of imposing a short divisor at every sufficiently large detecting prime. -/
namespace ThreeCubesResearch.CubeDetect

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open Sieve
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {R C B K : ℕ} {E : ℕ → ℕ → Prop} {J : ℝ}

theorem cost (u : 0< L) (i : 3 ∣ L) (v : Noncube m) (g : Large L S) (r : Rare E J)
    (t : ∀ p, Detect L m p → B< p → Covered E C p) (k : 0< K) :
    Real.log 2/(3*L.totient) * rho S ≤
     (J/K^2 + 192*((C:ℝ)+1)*K*rho S^2 + rho S^2)*65536 := by
  have a := g.primes
  have w : ∀ q ∈ S, Nat.Prime q ∧ q.Coprime L := by
    intro q z
    obtain ⟨l,b⟩ := g q z
    exact ⟨l,l.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt u (by omega))⟩
  have j := filtered u i v w
  have jp := r.1
  have l := (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have p : Real.log 2/(3*L.totient) * rho S ≤
      2/(3*(L.totient:ℝ)) * (∏ q ∈ S, loss q) * Real.log 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (lower_loss g)
        (show 0≤2/(3*(L.totient:ℝ)) by positivity)) l)
    exact le_of_eq (by ring)
  apply p.trans
  apply j.power_le (by positivity)
  let x := 64*((C:ℝ)+1+K)*modulus S
  have wp := rho_pos a
  filter_upwards [absorb (w:=rho S^2) (x:=x) (by positivity),eventually_ge_atTop B,
    eventually_ge_atTop 2] with R h b n
  apply (partition a r (A:=Clean L m S) (fun _ y => ⟨y.1.1,y.2⟩)
    (fun _ e => t _ e.1) k b n).trans
  push_cast
  unfold x at h
  linarith only [h]

#print axioms cost
end

end ThreeCubesResearch.CubeDetect

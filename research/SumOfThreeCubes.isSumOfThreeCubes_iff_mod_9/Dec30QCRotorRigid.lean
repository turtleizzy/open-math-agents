import Dec30QCRotorLcm

/-! Uniform integer divisibility from the bounded family of congruences. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
theorem Free.prod [ρ : Arity] {P : Base} {m : ℕ} (h : Free P m) (v : V) : m.Coprime (P.prod v) :=
  Nat.Coprime.prod_right fun i _ => (h i).symm.pow_right _

attribute [local instance] sixSize

theorem Input.rigid (P : Base) (C : ℤ) (hC : 0 ≤ C) :
    ∃ m : ℕ, 0 < m ∧ ∃ J : ℕ, ∀ {Y : ℕ} {w z : ℤ},
      J < Y → Free P (Y^4) → Input P C Y w z → (Y:ℤ)^4 ∣ m*w := by
  let M := ∑ i, P.p i
  have hM : ∀ i, P.p i ≤ M := fun i => Finset.single_le_sum
    (f:=P.p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have pM := (P.prime 0).pos.trans_le (hM 0)
  obtain ⟨m,hm,N,hn⟩ := Input.small P C M (2*M^2) hC pM (by positivity)
  let u : V := fun _ => N
  let L := P.prod u
  refine ⟨m,hm,L^6*M,?_⟩
  intro Y w z hy h f
  have hY : 0 < Y := Nat.zero_lt_of_lt hy
  apply Narrow.force (P:=P) _ hM hY (P.prod_pos u) hy
  intro v lo hi
  have e : P.prod (u+v) = L*P.prod v := P.prod_add _ _
  rw [← e] at lo hi ⊢
  exact (hn f h hY (u+v) (fun i => Nat.le_add_right _ _) lo hi).ready (h.prod _)

#print axioms Input.rigid

end
end Rotor

end ThreeCubesResearch.QC

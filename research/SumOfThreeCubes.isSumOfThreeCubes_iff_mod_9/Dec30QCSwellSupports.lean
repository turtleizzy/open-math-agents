import Dec30QCSwellApprox

/-! Three disjoint supports remove the unknown location of the irrational local limits. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

attribute [local instance] Rotor.threeSize

structure Sets where
  support : Fin 3 → Finset ℕ
  nonempty : ∀ i, (support i).Nonempty
  prime : ∀ i, ∀ p ∈ support i, p.Prime
  odd : ∀ i, ∀ p ∈ support i, Odd p
  separate : ∀ i j, ∀ p, p ∈ support i → p ∈ support j → i=j

theorem Sets.usable (F : Sets) (row : Row n T) (s : Slow 1 3 T)
    (no : ¬ IsSumOfThreeCubes n) : ∃ i, Active T (F.support i) := by
  by_contra! bad
  have e (i : Fin 3) : ∃ p ∈ F.support i, Rotor.RationalAt T p := by
    by_contra! h
    exact bad i (fun p x => ⟨F.prime i p x,h p x⟩)
  choose a m t using e
  let P : Rotor.Base := ⟨a,fun i => F.prime i _ (m i),fun i => F.odd i _ (m i),
    fun i j y => F.separate i j _ (m i) (by rw [y];exact m j)⟩
  exact no (Tunnel.represents ⟨T,P,row,s,t⟩)

theorem in_band (p0 : p ∈ S) (hp : p.Prime) (l : p ≤ b) :
    ∃ q, Supported S q ∧ 2^(3*b^2) ≤ q ∧ q ≤ 2^(3*b^2+b) := by
  let j := Nat.log p (2^(3*b^2))
  have t : p^j ≤ 2^(3*b^2) := Nat.pow_log_le_self _ (by positivity)
  have e : 2^(3*b^2) < p^(j+1) := Nat.lt_pow_succ_log_self hp.one_lt _
  refine ⟨_,power_support hp p0 (j+1),e.le,?_⟩
  rw [pow_succ,pow_add]
  exact Nat.mul_le_mul t (l.trans Nat.lt_two_pow_self.le)

#print axioms Sets.usable
#print axioms in_band
end
end Swell

end ThreeCubesResearch.QC

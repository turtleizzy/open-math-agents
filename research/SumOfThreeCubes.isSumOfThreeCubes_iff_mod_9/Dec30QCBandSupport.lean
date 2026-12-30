import Dec30QCLocalCriterion

/-! Assembling fixed multipliers over a finite set of active prime directions. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def Active (T : ℕ → Vec) (S : Finset ℕ) :=
  ∀ p ∈ S, Nat.Prime p ∧ ¬ Rotor.RationalAt T p

structure Supported (S : Finset ℕ) (q : ℕ) : Prop where
  pos : 0 < q
  cover : ∀ p, Nat.Prime p → p ∣ q → p ∈ S

theorem Supported.down (h : Supported S q) (e : r ∣ q) : Supported S r :=
  ⟨Nat.pos_of_dvd_of_pos e h.pos,fun p hp d => h.cover p hp (d.trans e)⟩

theorem Supported.coprime (h : Supported S q) (f : Active T S)
    (hp : p.Prime) (e : Rotor.RationalAt T p) : p.Coprime q :=
  hp.coprime_iff_not_dvd.mpr fun d => (f p (h.cover p hp d)).2 e

theorem assemble {P : ℕ → ℤ → Prop}
    (h : ∀ p ∈ S, ∃ K : ℤ, 0 < K ∧ ∀ q i x, Supported S q → p^i ∣ q →
      P q x → (p:ℤ)^i ∣ x*K) :
    ∃ K : ℤ, 0 < K ∧ ∀ q x, Supported S q → P q x → (q:ℤ) ∣ x*K := by
  classical
  have e : ∀ p : ℕ, ∃ K : ℤ, 0 < K ∧ ∀ q i x, p ∈ S → Supported S q → p^i ∣ q →
      P q x → (p:ℤ)^i ∣ x*K := by
    intro p
    by_cases f : p ∈ S
    · obtain ⟨K,v,w⟩ := h p f
      exact ⟨K,v,fun q i x _ => w q i x⟩
    exact ⟨1,by decide,fun _ _ _ fp => (f fp).elim⟩
  choose K k g using e
  refine ⟨∏ p ∈ S, K p,Finset.prod_pos fun p _ => k p,?_⟩
  intro q x s u
  rw [Int.natCast_dvd]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p i hp d
  by_cases t : i=0
  · simp [t]
  have b := s.cover p hp ((dvd_pow_self _ t).trans d)
  rw [← Int.natCast_dvd,Nat.cast_pow]
  exact (g p q i x b s d u).trans (mul_dvd_mul_left x (Finset.dvd_prod_of_mem K b))

#print axioms assemble
end
end Band

end ThreeCubesResearch.QC

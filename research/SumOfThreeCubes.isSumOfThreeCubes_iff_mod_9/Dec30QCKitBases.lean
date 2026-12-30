import Dec30QCKitCRT

/-! One row of centers over all moduli supported by a branch. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {S : Set ℕ} {n c : ℤ}

theorem roots (h : ∀ p ∈ S, p.Prime → Local c p) :
    ∃ a : ℕ → ℤ, (∀ q, Over S q → (q:ℤ) ∣ a q^3-c) ∧
      ∀ q r : ℕ, Over S r → q ∣ r → a q ≡ a r [ZMOD (q:ℤ)] := by
  have one (p : ℕ) : ∃ f : ℕ → ℤ, p ∈ S → p.Prime →
      (∀ j, (p:ℤ)^j ∣ f j^3-c) ∧
      (∀ i j, i ≤ j → f i ≡ f j [ZMOD (p:ℤ)^i]) := by
    by_cases e : p ∈ S ∧ p.Prime
    · obtain ⟨f,hf⟩ := sequence_ready e.2 (h p e.1 e.2)
      exact ⟨f,fun _ _ => hf⟩
    exact ⟨0,fun a b => (e ⟨a,b⟩).elim⟩
  choose f hf using one
  obtain ⟨a,ha⟩ := assemble f
  refine ⟨a,fun q hq => ?_,fun q r hr d => ha.compat
    (fun p mp hp => (hf p mp hp).2) hr d⟩
  rw [←Int.modEq_iff_dvd]
  apply merge hq.1
  intro p m
  exact (Int.modEq_iff_dvd.mpr
    ((hf p (hq.2 p m) (Nat.prime_of_mem_primeFactors m)).1 _)).trans
      (((ha q p m).pow 3).symm)

theorem prime_cop {p : ℕ} {m : ℤ} (hp : p.Prime) :
    IsCoprime (p:ℤ) m ↔ ¬p∣m.natAbs := by
  simpa [Int.isCoprime_iff_nat_coprime] using hp.coprime_iff_not_dvd (n:=m.natAbs)

namespace Branch

variable (b : Branch n c)

def safe : Set ℕ := {p : ℕ | Local c p ∧ IsCoprime (p:ℤ) b.delta}

theorem cop {q : ℕ} (h : Over b.safe q) : IsCoprime (q:ℤ) b.delta := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  apply Nat.coprime_of_dvd'
  intro p hp d e
  exact ((prime_cop hp).mp (h.2 p (Nat.mem_primeFactors.mpr ⟨hp,d,h.1.ne'⟩)).2 e).elim

theorem bases :
    ∃ P : ℕ → Vec,
      (∀ q, Over b.safe q → (q:ℤ) ∣ cube (P q)-n ∧
        ∃ t D : ℤ, (q:ℤ) ∣ t^3-c ∧ IsCoprime (q:ℤ) D ∧ Tracks b.R b.s D q t (P q)) ∧
      ∀ q r : ℕ, Over b.safe r → q ∣ r → ∀ i, P q i ≡ P r i [ZMOD (q:ℤ)] := by
  obtain ⟨a,ha,e⟩ := roots (S:=b.safe) (c:=c) (fun _ m _ => m.1)
  have select (q : ℕ) : ∃ x, Over b.safe q → b.QuotAt (q:ℤ) (a q) x := by
    by_cases g : Over b.safe q
    · obtain ⟨x,hx⟩ := b.point (b.cop g) (ha q g)
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h => (g h).elim⟩
  choose P hP using select
  refine ⟨P,fun q hq => ?_,fun q r hr d => ?_⟩
  · have h := b.cop hq
    have k := ha q hq
    exact ⟨(hP q hq).hit h k,a q,b.W (a q),k,b.unit h k,
      b.track k (fun i => ((hP q hq) i).dvd)⟩
  have u := hr.down d
  exact (hP q u).unique ((hP r hr).restrict (by exact_mod_cast d)) (b.cop u) (ha q u) (e q r hr d)

#print axioms bases
end Branch

end Kit

end ThreeCubesResearch.QC

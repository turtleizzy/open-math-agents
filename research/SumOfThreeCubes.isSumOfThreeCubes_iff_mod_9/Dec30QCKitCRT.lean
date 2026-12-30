import Dec30QCKitLift
import Mathlib.Data.Nat.ChineseRemainder

/-! Compatibility of arbitrary prime power data under divisibility. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

def Over (S : Set ℕ) (q : ℕ) := 0 < q ∧ ∀ p ∈ q.primeFactors, p ∈ S

variable {q r p : ℕ} {S S' : Set ℕ}

theorem Over.down (h : Over S r) (d : q ∣ r) : Over S q := by
  have p := Nat.pos_of_dvd_of_pos d h.1
  refine ⟨p,fun l hl => ?_⟩
  obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp hl
  exact h.2 _ (Nat.mem_primeFactors.mpr ⟨a,dvd_trans b d,h.1.ne'⟩)

theorem Over.pow (h : Over S q) (k : ℕ) : Over S (q^k) := by
  have p := pow_pos h.1 k
  refine ⟨p,fun l hl => ?_⟩
  obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp hl
  exact h.2 _ (Nat.mem_primeFactors.mpr ⟨a,a.dvd_of_dvd_pow b,h.1.ne'⟩)

theorem Over.mono (h : Over S q) (i : S ⊆ S') : Over S' q :=
  ⟨h.1,fun p hp => i (h.2 p hp)⟩

theorem over_prime (hp : p.Prime) (m : p ∈ S) (k : ℕ) : Over S (p^k) := by
  apply Over.pow
  refine ⟨hp.pos,fun l ml => ?_⟩
  obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp ml
  exact ((Nat.prime_dvd_prime_iff_eq a hp).mp b).symm ▸ m

theorem merge {x y : ℤ} (hq : 0 < q)
    (h : ∀ p ∈ q.primeFactors, x ≡ y [ZMOD (p:ℤ)^(q.factorization p)]) :
    x ≡ y [ZMOD (q:ℤ)] := by
  rw [Int.modEq_iff_dvd,Int.natCast_dvd]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p i hp d
  by_cases hi : i=0
  · simp [hi]
  have m := Nat.mem_primeFactors.mpr ⟨hp,dvd_trans (dvd_pow_self _ hi) d,hq.ne'⟩
  rw [←Int.natCast_dvd,Int.natCast_pow]
  exact dvd_trans (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization hq.ne').mp d)) (h p m).dvd

def CRT (a : ℕ → ℕ → ℤ) (x : ℕ → ℤ) :=
  ∀ q p : ℕ, p ∈ q.primeFactors → x q ≡ a p (q.factorization p) [ZMOD (p:ℤ)^(q.factorization p)]

theorem assemble (a : ℕ → ℕ → ℤ) : ∃ x, CRT a x := by
  have select (q : ℕ) :
      ∃ z : ℤ, ∀ p ∈ q.primeFactors, z ≡ a p (q.factorization p) [ZMOD (p:ℤ)^(q.factorization p)] := by
    let f : ℕ → ℕ := fun p => p^(q.factorization p)
    have nz (p : ℕ) (m : p∈q.primeFactors) : f p ≠ 0 :=
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors m).ne_zero
    have cp : Set.Pairwise (q.primeFactors:Set ℕ) (fun i j => (f i).Coprime (f j)) :=
      fun _ hi _ hj ne => Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hi)
        (Nat.prime_of_mem_primeFactors hj) ne
    let v (p : ℕ) := (a p (q.factorization p):ZMod (f p)).val
    obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset v f q.primeFactors nz cp
    refine ⟨t,fun p m => ?_⟩
    let : NeZero (f p) := ⟨nz p m⟩
    rw [← Int.natCast_pow,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
    change (t:ZMod (f p))=_
    rw [(ZMod.natCast_eq_natCast_iff ..).mpr (ht p m)]
    simp [v]
  exact ⟨fun q => (select q).choose,fun q => (select q).choose_spec⟩

theorem CRT.compat {a : ℕ → ℕ → ℤ} {x : ℕ → ℤ} (c : CRT a x)
    (e : ∀ p ∈ S, p.Prime → ∀ i j, i ≤ j → a p i ≡ a p j [ZMOD (p:ℤ)^i])
    (h : Over S r) (d : q ∣ r) : x q ≡ x r [ZMOD (q:ℤ)] := by
  have b := h.down d
  apply merge b.1
  intro p mp
  obtain ⟨hp,dq,_⟩ := Nat.mem_primeFactors.mp mp
  have mr := Nat.mem_primeFactors.mpr ⟨hp,dvd_trans dq d,h.1.ne'⟩
  have l : q.factorization p ≤ r.factorization p :=
    (hp.pow_dvd_iff_le_factorization h.1.ne').mp (dvd_trans (Nat.ordProj_dvd _ _) d)
  exact ((c q p mp).trans (e p (b.2 p mp) hp _ _ l)).trans
    ((c r p mr).symm.of_dvd (pow_dvd_pow _ l))

#print axioms CRT.compat

end Kit

end ThreeCubesResearch.QC

import SpliceShape
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic

/-! Choosing the Richmond parameter with finitely many residue conditions
and an additional characteristic-zero polynomial avoidance condition. -/
namespace ThreeCubesResearch.UniformParameter
open Polynomial

theorem select {J : ℕ} (hJ : J≠0) (s₃ : ZMod 9) (ok : (p : ℕ) → ZMod p → Prop)
    (hw : ∀ p : ℕ, p.Prime → p≠3 → p∣J → ∃ x : ZMod p, ok p x)
    (F : ℤ[X]) (hF : F≠0) :
    ∃ s : ℤ, (s:ZMod 9)=s₃ ∧ F.eval s≠0 ∧
      ∀ p : ℕ, p.Prime → p≠3 → p∣J → ok p s := by
  classical
  let S := J.primeFactors.filter fun p => p≠3
  let I := {p // p∈S}
  have mem (i : I) : i.val.Prime ∧ i.val≠3 ∧ i.val∣J := by
    obtain ⟨p,ne⟩ := Finset.mem_filter.1 i.property
    exact ⟨Nat.prime_of_mem_primeFactors p,ne,Nat.dvd_of_mem_primeFactors p⟩
  choose w prop using fun i : I => hw i.val (mem i).1 (mem i).2.1 (mem i).2.2
  let m : Option I → ℕ | none => 9 | some i => i.val
  let v : Option I → ℕ | none => s₃.val | some i => (w i).val
  have cop3 (i : I) : i.val.Coprime 9 :=
    (show i.val.Coprime 3 from (Nat.coprime_primes (mem i).1 Nat.prime_three).2 (mem i).2.1).pow_right 2
  have cop : Set.Pairwise (Finset.univ : Finset (Option I)) (fun i j => (m i).Coprime (m j)) := by
    intro i _ j _ h
    cases i with
    | none => cases j with
      | none => contradiction
      | some j => exact (cop3 j).symm
    | some i => cases j with
      | none => exact cop3 i
      | some j =>
        exact (Nat.coprime_primes (mem i).1 (mem j).1).2 (fun e => h (congrArg some (Subtype.ext e)))
  have mn (i : Option I) : m i≠0 := by cases i with
    | none => exact (by decide : 9≠0)
    | some i => exact (mem i).1.ne_zero
  let base := Nat.chineseRemainderOfFinset v m Finset.univ (fun i _ => mn i) cop
  let N := (9*J:ℕ)
  obtain ⟨k,hk⟩ := PrescribedSplice.avoid_on_AP F hF base.val (N:ℤ)
    (by exact_mod_cast (Nat.mul_ne_zero (by decide : 9≠0) hJ))
  let s : ℤ := base.val+k*N
  have red (i : Option I) : (s:ZMod (m i))=v i := by
    have dv : m i∣N := by cases i with
      | none => exact dvd_mul_right 9 J
      | some i => exact dvd_mul_of_dvd_right (mem i).2.2 9
    have zz : (N:ZMod (m i))=0 := (ZMod.natCast_eq_zero_iff ..).2 dv
    have h := (ZMod.natCast_eq_natCast_iff ..).2 (base.property i (Finset.mem_univ i))
    simpa [s,zz] using h
  refine ⟨s,?_,hk,?_⟩
  · simpa [m,v] using red none
  · intro p hp h3 d
    let i : I := ⟨p,Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp,d,hJ⟩,h3⟩⟩
    let : NeZero p := ⟨hp.ne_zero⟩
    let : NeZero i.val := ⟨(mem i).1.ne_zero⟩
    have eq : (s:ZMod p)=w i := by simpa [m,v] using red (some i)
    exact eq.symm ▸ prop i

#print axioms select
end ThreeCubesResearch.UniformParameter

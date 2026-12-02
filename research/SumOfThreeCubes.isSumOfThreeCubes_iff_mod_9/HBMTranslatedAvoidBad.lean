import HBMTranslatedFixedDivisor
import Mathlib.Data.Nat.ChineseRemainder

/-! Refining a scalar translate to avoid any fixed set of bad primes while
preserving the absence of a fixed prime divisor. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedAvoidBad
open PrimeDenominatorForms HBMTranslatedFixedDivisor Finset

private theorem select {K : ℕ} (pos : 0<K) (values : K.primeFactors → ℤ) :
    ∃ u : ℤ,∀ i : K.primeFactors,(u:ZMod i.val)=values i := by
  classical
  let S := K.primeFactors
  have prime (p : S) := Nat.prime_of_mem_primeFactors p.property
  let residue (p : S) := ((values p:ℤ):ZMod p.val).val
  have pair : Set.Pairwise (univ : Finset S) (fun i j : S => i.val.Coprime j.val) :=
    fun i _ j _ ne => (Nat.coprime_primes (prime i) (prime j)).2 (fun eq => ne (Subtype.ext eq))
  obtain ⟨u,hu⟩ := Nat.chineseRemainderOfFinset residue (fun i : S => i.val) univ
    (fun i _ => (prime i).ne_zero) pair
  refine ⟨u,fun i => ?_⟩
  let : NeZero i.val := ⟨(prime i).ne_zero⟩
  have eq := (ZMod.natCast_eq_natCast_iff ..).2 (hu i (mem_univ i))
  simpa [residue] using eq

/-- The new indices in the original progression are u+K i and v+K j.
Every point in the new progression avoids K, and the original fixed-divisor
hypothesis still holds at every prime of the new progression. -/
theorem refine {a b c d r s : ℤ} {K M : ℕ} (pos : 0<K)
    (fixed : ∀ p : ℕ,p.Prime → ∃ i j : ℤ,¬(p:ℤ)∣form a b c d (r+M*i) (s+M*j)) :
    ∃ u v : ℤ,
      (∀ i j : ℤ, Nat.Coprime K (form a b c d ((r+M*u)+(M*K:ℕ)*i) ((s+M*v)+(M*K:ℕ)*j)).natAbs) ∧
      (∀ p : ℕ,p.Prime → ∃ i j : ℤ,¬(p:ℤ)∣form a b c d ((r+M*u)+(M*K:ℕ)*i) ((s+M*v)+(M*K:ℕ)*j)) := by
  classical
  choose X Y valid using fun p : K.primeFactors => fixed p.val (Nat.prime_of_mem_primeFactors p.2)
  obtain ⟨u,uEq⟩ := select pos X
  obtain ⟨v,vEq⟩ := select pos Y
  have avoid (p : ℕ) (hp : p.Prime) (pk : p∣K) (i j : ℤ) :
      ¬(p:ℤ)∣form a b c d ((r+M*u)+(M*K:ℕ)*i) ((s+M*v)+(M*K:ℕ)*j) := by
    let idx : K.primeFactors := ⟨p,Nat.mem_primeFactors.2 ⟨hp,pk,pos.ne'⟩⟩
    have k0 : (K:ZMod p)=0 := (CharP.cast_eq_zero_iff (ZMod p) p K).2 pk
    have ue : (u:ZMod p)=X idx := uEq idx
    have ve : (v:ZMod p)=Y idx := vEq idx
    intro dvd
    apply valid idx
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 dvd
    simpa only [form,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_mul,k0,mul_zero,zero_mul,add_zero,ue,ve] using eq
  refine ⟨u,v,fun i j => Nat.coprime_of_dvd (fun p hp pk h => avoid p hp pk i j (Int.natAbs_dvd_natAbs.1 (by simpa using h))),?_⟩
  intro p hp
  by_cases pk : p∣K
  · exact ⟨0,0,avoid p hp pk 0 0⟩
  by_contra! every
  have obstruction := (local_fixed_iff hp).1 every
  by_cases pm : p∣M
  · have e := obstruction
    rw [if_pos (dvd_mul_of_dvd_left pm K)] at e
    have zero : (M:ZMod p)=0 := (CharP.cast_eq_zero_iff (ZMod p) p M).2 pm
    obtain ⟨i,j,nd⟩ := fixed p hp
    apply nd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 e
    simpa only [form,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,zero,zero_mul,add_zero] using eq
  · rw [if_neg (fun h => (hp.dvd_mul.1 h).elim pm pk)] at obstruction
    obtain ⟨i,j,nd⟩ := fixed p hp
    exact nd (obstruction _ _)
#print axioms refine
end ThreeCubesResearch.HBMTranslatedAvoidBad

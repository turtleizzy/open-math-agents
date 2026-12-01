import WestzynthiusSurvivors
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Primorial

namespace A399669.Westzynthius
open Finset

/-- Assign the offsets missed by the first sieve to distinct primes in (Y,2Y]. -/
theorem assign_residues (A Z Y : ℕ) (P : Finset ℕ) (hZY : Z≤Y)
    (hP : ∀p∈P,p.Prime ∧ A<p ∧ p≤Z)
    (hcard : (survivors A Z Y P).card ≤ ((2*Y).primesLE \ Y.primesLE).card) :
    ∃ a : ℕ → ℕ, ∀t∈Icc 1 (A*Y), ∃p∈(2*Y).primesLE, t ≡ a p [MOD p] := by
  classical
  let S := survivors A Z Y P
  let R := (2*Y).primesLE \ Y.primesLE
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card R by simpa [S,R] using hcard)
  let a (p : ℕ) := if p∈P then 1 else if h : ∃ t : S, (e t).val=p then (Classical.choose h).val else 0
  refine ⟨a,?_⟩
  intro t ht
  by_cases hP1 : ∃p∈P,t ≡ 1 [MOD p]
  · obtain ⟨p,hp,he⟩ := hP1
    exact ⟨p,Nat.mem_primesLE.2 ⟨by have := (hP p hp).2.2;omega,(hP p hp).1⟩,by simpa [a,hp] using he⟩
  by_cases hmid : ∃p∈Y.primesLE,Z<p ∧ p∣t
  · obtain ⟨p,hp,hz,hd⟩ := hmid
    have hpP : p∉P := fun h => hz.not_ge (hP p h).2.2
    have hno : ¬∃ s : S,(e s).val=p := by
      rintro ⟨s,he⟩
      exact (mem_sdiff.1 (e s).property).2 (he ▸ hp)
    refine ⟨p,Nat.mem_primesLE.2 ⟨by have := (Nat.mem_primesLE.1 hp).1;omega,(Nat.mem_primesLE.1 hp).2⟩,?_⟩
    simpa only [a,if_neg hpP,dif_neg hno] using (Nat.modEq_zero_iff_dvd.2 hd)
  have htS : t∈S := mem_filter.2 ⟨ht,fun p hp h => hP1 ⟨p,hp,h⟩,fun p hp hz hd => hmid ⟨p,hp,hz,hd⟩⟩
  let s : S := ⟨t,htS⟩
  let p := (e s).val
  have hp := mem_sdiff.1 (e s).property
  have hpP : p∉P := fun h => hp.2 (Nat.mem_primesLE.2 ⟨(hP p h).2.2.trans hZY,(hP p h).1⟩)
  have hex : ∃ u : S,(e u).val=p := ⟨s,rfl⟩
  have he : Classical.choose hex=s := e.injective (Subtype.ext (Classical.choose_spec hex))
  exact ⟨p,hp.1,by simp only [a,if_neg hpP,dif_pos hex,he];rfl⟩

/-- A covering system gives a prime-free interval starting between one and two primorials. -/
theorem realize_cover (L Y : ℕ) (a : ℕ → ℕ)
    (hcover : ∀t∈Icc 1 L,∃p∈(2*Y).primesLE,t ≡ a p [MOD p]) :
    ∃ x, primorial (2*Y)≤x ∧ x≤2*primorial (2*Y) ∧ ∀t∈Icc 1 L,¬(x+t).Prime := by
  classical
  let F := (2*Y).primesLE
  let M := primorial (2*Y)
  have hF (p : ℕ) (hp : p∈F) : id p≠0 := (Nat.mem_primesLE.1 hp).2.ne_zero
  have hcop : Set.Pairwise (↑F : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun _ hp _ hq h => (Nat.coprime_primes (Nat.mem_primesLE.1 hp).2 (Nat.mem_primesLE.1 hq).2).2 h
  let w := Nat.chineseRemainderOfFinset a id F hF hcop
  have hw : w.val<M := Nat.chineseRemainderOfFinset_lt_prod a id hF hcop
  let x := 2*M-w.val
  have hx : x+w.val=2*M := by dsimp [x];omega
  refine ⟨x,by change M≤x;omega,by change x≤2*M;omega,?_⟩
  intro t ht hprime
  obtain ⟨p,hp,he⟩ := hcover t ht
  have hdiv : p∣M := Finset.dvd_prod_of_mem id hp
  have hzero : x+w.val ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 (hx ▸ dvd_mul_of_dvd_right hdiv 2)
  have hd := Nat.modEq_zero_iff_dvd.1 (((he.trans (w.property p hp).symm).add_left x).trans hzero)
  have hpM := Nat.le_of_dvd (primorial_pos (2*Y)) hdiv
  exact (Nat.prime_def_lt'.1 hprime).2 p (Nat.mem_primesLE.1 hp).2.two_le (by have := (mem_Icc.1 ht).1;omega) hd

end A399669.Westzynthius
#print axioms A399669.Westzynthius.assign_residues
#print axioms A399669.Westzynthius.realize_cover

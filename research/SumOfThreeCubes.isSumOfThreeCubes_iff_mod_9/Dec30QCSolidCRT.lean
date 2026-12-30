import Dec30QCSolidDet
import Dec30QCLineCRT

/-! An elementary CRT selector avoids all possible repeated prime zeros outside the prescribed modulus. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

theorem pick {m : ℤ} (hm : m ≠ 0) (f : ℕ → ℤ) :
    ∃ t : ℤ, 0 ≤ t ∧ t < |m| ∧ ∀ p : ℕ, p.Prime → (p:ℤ) ∣ m →
      (t:ZMod p)=(f p:ZMod p) := by
  have hs : ∀ p ∈ m.natAbs.primeFactors, p.Prime :=
    fun _ h => Nat.prime_of_mem_primeFactors h
  obtain ⟨a,_,ha⟩ := Line.choose_res hs (q:=fun p => p)
    (fun p _ => ⟨1,(pow_one p).symm⟩) (fun p => (f p:ZMod p)) 0
  refine ⟨a%m,Int.emod_nonneg _ hm,Int.emod_lt_abs _ hm,?_⟩
  intro p hp pd
  have e := ha p (Nat.mem_primeFactors.mpr
    ⟨hp,Int.natCast_dvd.mp pd,mt Int.natAbs_eq_zero.mp hm⟩)
  have d : (m:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr pd
  rw [Int.emod_def]
  push_cast
  rw [d,zero_mul,sub_zero]
  exact e

theorem above {p : ℕ} {k : ℤ} (hp : p.Prime) (hk : 30 ∣ k)
    (u : ¬(p:ℤ) ∣ k) : 6 < p := by
  by_contra! h
  have e : p ∣ 30 := by revert hp; interval_cases p <;> decide
  exact u (dvd_trans (show (p:ℤ) ∣ (30:ℤ) by exact_mod_cast e) hk)

namespace Form
variable {k : ℤ} {g : Form}

theorem select (hd : g.det ≠ 0) (hk : 30 ∣ k) :
    ∃ t : ℤ, 0 ≤ t ∧ t < |g.det| ∧ ∀ p : ℕ, p.Prime → ¬(p:ℤ) ∣ k →
      ¬((p:ℤ)^2 ∣ (g.val (k*t)).norm ∧
        (p:ℤ)^2 ∣ (g.val (k*(t+p))).norm) := by
  have d := g.translated k
  have h (p : ℕ) : ∃ i : ℤ, p.Prime → ¬(p:ℤ) ∣ k →
      ¬(p:ℤ) ∣ (g.val (k*i)).norm := by
    by_cases b : p.Prime ∧ ¬(p:ℤ) ∣ k
    · obtain ⟨i,hi⟩ := d.unit b.1 (above b.1 hk b.2)
        (fun e => b.2 ((prime b.1).dvd_of_dvd_pow e))
      exact ⟨i,fun _ _ => hi⟩
    · exact ⟨0,fun h₁ h₂ => (b ⟨h₁,h₂⟩).elim⟩
  choose f hf using h
  obtain ⟨t,ht,hu,hr⟩ := pick hd f
  refine ⟨t,ht,hu,?_⟩
  rintro p hp u ⟨e,e'⟩
  have hp3 : ¬(p:ℤ) ∣ 3 := fun h₁ => u (h₁.trans ((by decide : (3:ℤ) ∣ 30).trans hk))
  rw [mul_add] at e'
  have v := g.collision (prime hp) hp3 u e e'
  have a := d.stable (hr p hp v)
  apply hf p hp u
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  rw [←a]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans e)

end Form

#print axioms pick
#print axioms Form.select

end Flag.Solid

end ThreeCubesResearch.QC

import SplitPrimeSpectral
import SplitPrimePairZero
import SplitPrimeFourierCounts
import InertPrimeCancellation

/-! Lower bound at a nonzero residue and elementary bounds for zeros of a coordinate. -/
namespace ThreeCubesResearch.QC

namespace Draw

open SplitPrimeFourier Finset

abbrev Triple (p : ℕ) := (ZMod p × ZMod p) × ZMod p
variable {p : ℕ} [Fact p.Prime]

def Fiber (t : ZMod p) : Finset (Triple p) :=
  univ.filter fun x => x.1.1^3+x.1.2^3+x.2^3=t

theorem massive (large : 30 ≤ p) (t : ZMod p) (nz : t ≠ 0) :
    p^2 + 18*p ≤ 2*(Fiber t).card := by
  have eq : (Fiber t).card=triple p t := by simp [Fiber,triple,pointCount]
  rw [eq]
  by_cases pp : p%3=1
  · obtain ⟨d,bd,spec⟩ := SplitPrimeSpectral.spectrum pp (SplitPrimePairZero.pair_zero pp)
    have h := SplitPrimeFourierCounts.formula d spec t
    rw [if_neg nz,mul_zero,add_zero] at h
    have hp : (30:ℝ) ≤ p := by exact_mod_cast large
    have e : d ≤ p := by nlinarith
    have a : (p:ℝ)^2 + 18*p ≤ 2*(triple p t:ℝ) := by
      nlinarith [show (0:ℝ) ≤ p*(roots p t:ℝ) by positivity]
    exact_mod_cast a
  have hp : p%3 = 2 := by
    have hn : ¬ 3 ∣ p := by
      intro h
      have r := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Fact.out).mp h
      omega
    omega
  have one (m : ZMod p) : (∑ z : ZMod p, if m+z^3=t then 1 else 0) = (1:ℕ) := by
    obtain ⟨u,e⟩ := (InertPrimeCancellation.cube_bijective hp).surjective (t-m)
    have iff0 (z : ZMod p) : m+z^3=t ↔ z=u := by
      rw [add_comm,←eq_sub_iff_add_eq,←e]
      exact (InertPrimeCancellation.cube_bijective hp).injective.eq_iff
    simp_rw [iff0]
    simp
  unfold triple pointCount
  rw [Fintype.sum_prod_type]
  simp_rw [one]
  simp only [sum_const,card_univ,Fintype.card_prod,ZMod.card,smul_eq_mul,mul_one]
  nlinarith

theorem from_roots {α : Type*} (s : Finset α) (f : α → ZMod p)
    {k : ℕ} (pk : 0 < k) (y : ZMod p)
    (tozero : ∀ x ∈ s, (f x)^k=y) (inj : Set.InjOn f s) :
    s.card ≤ k := by
  apply le_trans _ (Polynomial.card_nthRoots k y)
  apply le_trans _ (Multiset.toFinset_card_le _)
  refine card_le_card_of_injOn f ?_ inj
  intro x hx
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots pk).mpr (tozero x hx))

theorem pair_bound (t : ZMod p) :
    (univ.filter fun v : ZMod p × ZMod p => v.1^3+v.2^3=t).card ≤ 3*p := by
  conv_rhs => rw [←ZMod.card p,←card_univ]
  apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) (fun _ _ => mem_univ _) 3
  intro c _
  apply from_roots _ Prod.snd (by norm_num : 0 < 3) (t-c^3)
  · intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    rw [← v,←(mem_filter.mp u).2]
    ring
  · intro x hx y hy e
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e

#print axioms massive
#print axioms pair_bound

end Draw

end ThreeCubesResearch.QC

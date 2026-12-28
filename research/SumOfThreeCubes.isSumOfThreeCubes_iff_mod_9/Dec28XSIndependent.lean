import Dec28XSSeparation
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Joint algebraic independence of the dyadic sums for disjoint recurring colors. -/
namespace ThreeCubesResearch.XS.Sparse
open Finset

variable {ι : Type*} [DecidableEq ι] {S : Set ℕ} {C : ℕ} {c : ℕ → ι}
  {A : Finset (ι →₀ ℕ)}

noncomputable def series (S : Set ℕ) (c : ℕ → ι) (i : ι) : Digits := by
  classical
  exact {
    val := fun j => block (slice S j) c i
    step := fun j => if j∈S ∧ c j=i then 1 else 0
    short := fun j => by split <;> decide
    next := fun j => by
      simp only [block,slice,filter_filter,sum_filter,sum_range_succ]
      split <;> simp
  }

theorem nonzero (g : Gap S C) (hc : Recurs S c) (hA : A.Nonempty)
    (p : (ι →₀ ℕ) → ℤ) (nz : ∀ a∈A, p a≠0) :
    (∑ a ∈ A, (p a:ℤ_[2]) * ∏ i ∈ a.support, (series S c i).lim^a i) ≠ 0 := by
  intro h
  obtain ⟨J,hj⟩ := separate g hc hA p nz
  have eq := congrArg (PadicInt.toZModPow J) h
  simp only [map_sum,map_mul,map_prod,map_pow,map_intCast,map_zero,
    Digits.read _ (le_refl J)] at eq
  apply hj
  rw [show (2:ℤ)^J=↑((2:ℕ)^J) by simp,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact eq

theorem denoms {κ : Type*} (A : Finset κ) (p : κ → ℚ) (nz : ∀ a∈A, p a≠0) :
    ∃ (D : ℕ) (q : κ → ℤ), ∀ a∈A, q a≠0 ∧ (q a:ℚ)=D*p a := by
  let D := ∏ i ∈ A, (p i).den
  have dp : D ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => (p i).den_ne_zero)
  have hh (a : κ) : ∃ u : ℤ, a∈A → u≠0 ∧ (u:ℚ)=D*p a := by
    by_cases h : a∈A
    · obtain ⟨m,hm⟩ : (p a).den ∣ D := dvd_prod_of_mem _ h
      have eq : (((p a).num*m:ℤ):ℚ)=D*p a := by
        push_cast
        rw [hm,Nat.cast_mul,←Rat.mul_den_eq_num]
        ring
      refine ⟨_,fun _ => ⟨?_,eq⟩⟩
      intro e
      rw [e,Int.cast_zero] at eq
      exact (mul_ne_zero (Nat.cast_ne_zero.mpr dp) (nz _ h)) eq.symm
    · exact ⟨0,fun he => (h he).elim⟩
  choose q eq using hh
  exact ⟨D,q,eq⟩

noncomputable def scalar (S : Set ℕ) (c : ℕ → ι) (i : ι) : ℚ_[2] :=
  (series S c i).lim

theorem independent (g : Gap S C) (hc : Recurs S c) :
    AlgebraicIndependent ℚ (scalar S c) := by
  apply algebraicIndependent_iff.mpr
  intro p h
  by_contra ne
  obtain ⟨D,q,e⟩ := denoms p.support (fun a => MvPolynomial.coeff a p)
    (fun _ h => MvPolynomial.mem_support_iff.mp h)
  apply nonzero g hc (MvPolynomial.support_nonempty.mpr ne) q (fun a h => (e a h).1)
  have hinj : Function.Injective (algebraMap ℤ_[2] ℚ_[2]) := fun _ _ h => Subtype.ext h
  apply hinj
  rw [map_zero,map_sum]
  have hd := congrArg (fun t : ℚ_[2] => (D:ℚ_[2])*t) h
  rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq] at hd
  rw [mul_sum,mul_zero] at hd
  refine Eq.trans ?_ hd
  apply sum_congr rfl
  intro a ha
  have eq := congrArg (algebraMap ℚ ℚ_[2]) (e a ha).2
  rw [map_intCast,map_mul,map_natCast] at eq
  rw [map_mul,map_intCast,eq,map_prod,mul_assoc]
  simp only [map_pow,PadicInt.algebraMap_apply,scalar]

#print axioms independent
end ThreeCubesResearch.XS.Sparse

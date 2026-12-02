import DegreeOneIdealCount
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.PrimeCounting

/-! Decompose finite prime-ideal sums by their rational prime, with a summable
upper bound for the residual-degree-at-least-two contribution. -/
noncomputable section
namespace ThreeCubesResearch.DegreeOnePrimeEuler
open NumberField Finset Ideal
variable (K : Type*) [Field K] [NumberField K]

def base (P : Id K) := (P.under ℤ).absNorm
def degreeCount (p : ℕ) :=
  Nat.card {P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) // P.1.inertiaDeg ℤ=1}

private theorem card_over {p : ℕ} (hp:p.Prime) :
    Nat.card ((Ideal.span {(p:ℤ)}).primesOver (𝓞 K))≤Module.finrank ℤ (𝓞 K) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let s := Ideal.span {(p:ℤ)}
  let : Fintype (s.primesOver (𝓞 K)) := (Algebra.QuasiFinite.finite_primesOver (S:=𝓞 K) s).fintype
  change Nat.card (s.primesOver (𝓞 K)) ≤ _
  rw [Nat.card_eq_fintype_card,←Ideal.sum_ramification_inertia_eq_finrank s]
  rw [Fintype.card,card_eq_sum_ones]
  apply sum_le_sum
  intro P _
  let : P.1.IsPrime := P.2.1
  exact Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)

theorem degreeCount_le {p : ℕ} (hp : p.Prime) :
    degreeCount K p ≤ Module.finrank ℤ (𝓞 K) := by
  let : Finite ((Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) :=
    (Algebra.QuasiFinite.finite_primesOver (S:=𝓞 K) (Ideal.span {(p:ℤ)})).to_subtype
  exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (card_over K hp)

private theorem norm_at (P : Id K) (hp : Prime P) :
    (base K P).Prime ∧ (base K P)^(P.inertiaDeg ℤ)=P.absNorm ∧ 0<P.inertiaDeg ℤ := by
  let : P.IsPrime := Ideal.isPrime_of_prime hp
  let : NeZero P := ⟨hp.ne_zero⟩
  let : P.LiesOver (Ideal.span {((base K P:ℕ):ℤ)}) := Int.liesOver_span_absNorm P
  exact ⟨Nat.absNorm_under_prime P,Ideal.pow_inertiaDeg (base K P) P,Ideal.inertiaDeg_pos ..⟩

private theorem fiber_bound (Y p : ℕ) (hp : p.Prime) :
    ∑ P ∈ (primes K Y).filter (fun P => base K P=p), normInv K P ≤
      (degreeCount K p:ℝ)/p + (Module.finrank ℤ (𝓞 K):ℝ)/(p:ℝ)^2 := by
  classical
  let S := (primes K Y).filter (fun P => base K P=p)
  let T := S.filter (fun P => P.inertiaDeg ℤ=1)
  have prime {P : Id K} (h:P∈S) : Prime P := (mem_filter.mp (mem_filter.mp h).1).2
  have peq {P : Id K} (h:P∈S) : base K P=p := (mem_filter.mp h).2
  let castP (P:S) : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) :=
    ⟨P.1,Ideal.isPrime_of_prime (prime P.2),by
      rw [←peq P.2]; exact Int.liesOver_span_absNorm P.1⟩
  have inj : Function.Injective castP := fun _ _ h => Subtype.ext (congrArg (fun t : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) => t.1) h)
  let castT (P:T) : {P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) // P.1.inertiaDeg ℤ=1} :=
    ⟨castP ⟨P.1,(mem_filter.mp P.2).1⟩,(mem_filter.mp P.2).2⟩
  have injT : Function.Injective castT := fun _ _ h => Subtype.ext (congrArg (fun t => t.1.1) h)
  let : Fact p.Prime := ⟨hp⟩
  let : Finite ((Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) :=
    (Algebra.QuasiFinite.finite_primesOver (S:=𝓞 K) (Ideal.span {(p:ℤ)})).to_subtype
  have cardT : T.card≤degreeCount K p := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,degreeCount] using Nat.card_le_card_of_injective castT injT
  have cardS : S.card≤Module.finrank ℤ (𝓞 K) := by
    have cap := (Nat.card_le_card_of_injective castP inj).trans (card_over K hp)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using cap
  have pr : (0:ℝ)<p := by exact_mod_cast hp.pos
  have bound {P : Id K} (h:P∈S) : normInv K P ≤
      (if P.inertiaDeg ℤ=1 then (1:ℝ)/p else 0)+1/(p:ℝ)^2 := by
    obtain ⟨_,eq,pos⟩ := norm_at K P (prime h)
    rw [peq h] at eq
    by_cases one : P.inertiaDeg ℤ=1
    · simp only [one,pow_one] at eq
      rw [if_pos one,normInv,←eq,one_div]
      exact le_add_of_nonneg_right (by positivity)
    · have ge : 2≤P.inertiaDeg ℤ := by omega
      have pow : p^2≤P.absNorm := eq ▸ Nat.pow_le_pow_right hp.pos ge
      rw [if_neg one,zero_add,normInv,one_div]
      exact inv_anti₀ (by positivity) (by exact_mod_cast pow)
  calc
    _ ≤ ∑ P ∈ S, ((if P.inertiaDeg ℤ=1 then (1:ℝ)/p else 0)+1/(p:ℝ)^2) :=
      sum_le_sum (fun _ h => bound h)
    _ = T.card * ((1:ℝ)/p) + S.card * ((1:ℝ)/(p:ℝ)^2) := by
      rw [sum_add_distrib,←sum_filter]
      simp [T]
    _ ≤ _ := by
      simp only [div_eq_mul_inv,one_mul]
      gcongr

theorem ideal_primes_bound (Y : ℕ) :
    ∑ P ∈ primes K Y, normInv K P ≤
      (∑ p ∈ Nat.primesBelow (Y+1), (degreeCount K p:ℝ)/p) +
       (Module.finrank ℤ (𝓞 K):ℝ) * ∑' n:ℕ, (1:ℝ)/(n:ℝ)^2 := by
  classical
  have maps {P : Id K} (h:P∈primes K Y) : base K P ∈ Nat.primesBelow (Y+1) := by
    obtain ⟨hI,hP⟩ := mem_filter.mp h
    obtain ⟨prime,eq,pos⟩ := norm_at K P hP
    have le : base K P ≤ P.absNorm := eq ▸ (by simpa only [pow_one] using Nat.pow_le_pow_right prime.pos (show 1≤P.inertiaDeg ℤ from pos))
    exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (le.trans ((mem_ideals ..).mp hI).2),prime⟩
  calc
    _ = ∑ p ∈ Nat.primesBelow (Y+1), ∑ P ∈ (primes K Y).filter (fun P => base K P=p), normInv K P :=
      (sum_fiberwise_of_maps_to (fun _ h => maps h) _).symm
    _ ≤ ∑ p ∈ Nat.primesBelow (Y+1), ((degreeCount K p:ℝ)/p+
          (Module.finrank ℤ (𝓞 K):ℝ)/(p:ℝ)^2) :=
      sum_le_sum (fun p h => fiber_bound K Y p (Nat.prime_of_mem_primesBelow h))
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply add_le_add_right
      simp_rw [div_eq_mul_inv,one_mul,←Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Real.summable_nat_pow_inv.mpr (by decide : 1<2)).sum_le_tsum _ (fun _ _ => by positivity)

#print axioms ideal_primes_bound
end ThreeCubesResearch.DegreeOnePrimeEuler

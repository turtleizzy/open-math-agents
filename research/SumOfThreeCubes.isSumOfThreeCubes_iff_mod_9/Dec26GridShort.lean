import EisensteinResidual
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Data.Fintype.Pigeonhole

/-! A six-dimensional pigeonhole lemma over the Eisenstein integers.
The modulus can be composite and no coprimality condition on the evaluation
point is needed. -/
namespace ThreeCubesResearch.NormGrid
open EisensteinResidual QuadraticAlgebra

theorem card_modulus (C : Eis) : Nat.card (Eis ⧸ Ideal.span {C}) = C.norm.natAbs := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
    Ideal.absNorm_span_singleton, Algebra.norm_apply]
  exact congrArg Int.natAbs (det_toLinearMap_eq_norm C)

private theorem root (d m : ℕ) (hd : d ≠ 0) (hm : 0 < m) :
    ∃ t : ℕ, 0 < t ∧ t^d ≤ m ∧ m < (t+1)^d := by
  have ex : ∃ k : ℕ, m < (k+1)^d :=
    ⟨m, (Nat.lt_succ_self m).trans_le (Nat.le_self_pow hd _)⟩
  let t := Nat.find ex
  have ht : m < (t+1)^d := Nat.find_spec ex
  have pos : 0 < t := by
    by_contra! hz
    rw [show t = 0 by omega] at ht
    norm_num at ht
    omega
  refine ⟨t, pos, ?_, ht⟩
  have small : ¬ m < (t-1+1)^d := Nat.find_min ex (show t-1 < t by omega)
  rw [Nat.sub_add_cancel pos] at small
  exact le_of_not_gt small

private abbrev Digit (t : ℕ) := Fin (t+1) × Fin (t+1)

private def encode {t : ℕ} (i : Digit t) : Eis := ⟨i.1.val, i.2.val⟩

private theorem encode_inj {t : ℕ} {i j : Digit t} (e : encode i - encode j = 0) :
    i = j := by
  have h := sub_eq_zero.mp e
  have r : (i.1.val : ℤ) = j.1.val := congrArg re h
  have s : (i.2.val : ℤ) = j.2.val := congrArg im h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem encode_bound {t : ℕ} (i j : Digit t) :
    |(encode i - encode j).re| ≤ t ∧ |(encode i - encode j).im| ≤ t := by
  change |(i.1.val : ℤ) - j.1.val| ≤ t ∧ |(i.2.val : ℤ) - j.2.val| ≤ t
  rw [abs_le, abs_le]
  omega

private theorem short_box (z : ℤ) (C : Eis) (h : C ≠ 0) (r t u : ℕ)
    (hu : C.norm.natAbs < ((r+1)*(t+1)*(u+1))^2) :
    ∃ a b c : Eis, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ C ∣ a+b*(z:Eis)+c*(z:Eis)^2 ∧
      (|a.re| ≤ r ∧ |a.im| ≤ r) ∧ (|b.re| ≤ t ∧ |b.im| ≤ t) ∧ (|c.re| ≤ u ∧ |c.im| ≤ u) := by
  classical
  have pos := EisensteinResidual.norm_pos h
  let I := Ideal.span {C}
  have hc : Nat.card (Eis ⧸ I) = C.norm.natAbs := card_modulus C
  let : Finite (Eis ⧸ I) := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite (Eis ⧸ I)
  let eval (i : Digit r × Digit t × Digit u) :=
    encode i.1 + encode i.2.1 * (z:Eis) + encode i.2.2 * (z:Eis)^2
  have size : Fintype.card (Eis ⧸ I) < Fintype.card (Digit r × Digit t × Digit u) := by
    rw [← Nat.card_eq_fintype_card, hc]
    simp only [Digit, Fintype.card_prod, Fintype.card_fin]
    convert hu using 1
    ring
  obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k => Ideal.Quotient.mk I (eval k)) size
  refine ⟨encode i.1 - encode j.1, encode i.2.1 - encode j.2.1, encode i.2.2 - encode j.2.2,
    ?_, ?_, encode_bound _ _, encode_bound _ _, encode_bound _ _⟩
  · by_contra! hs
    exact hij (Prod.ext (encode_inj hs.1) (Prod.ext (encode_inj hs.2.1) (encode_inj hs.2.2)))
  · have hd : C ∣ eval i - eval j := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
    convert hd using 1
    unfold eval
    ring

/-- A nonzero quadratic polynomial with six short integral coefficients
whose value at z vanishes modulo C. -/
theorem short (z : ℤ) (C : Eis) (h : C ≠ 0) :
    ∃ a b c : Eis, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ C ∣ a+b*(z:Eis)+c*(z:Eis)^2 ∧
      ∃ T : ℤ, 0 < T ∧ T^6 ≤ C.norm ∧ ∀ u ∈ [a,b,c], |u.re| ≤ T ∧ |u.im| ≤ T := by
  have pos := EisensteinResidual.norm_pos h
  obtain ⟨t,ht,hl,hu⟩ := root 6 C.norm.natAbs (by decide) (by omega)
  obtain ⟨a,b,c,hne,hd,ha,hb,hc⟩ := short_box z C h t t t (by convert hu using 1; ring)
  refine ⟨a,b,c,hne,hd,t,by omega,?_,?_⟩
  · have hh : (t:ℤ)^6 ≤ (C.norm.natAbs:ℤ) := by exact_mod_cast hl
    rwa [Int.natCast_natAbs, abs_of_pos pos] at hh
  · intro u hu'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
    rcases hu' with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc

/-- The first and third coefficients can exchange a factor s in size.
The third coefficient may vanish when the requested scale is large. -/
theorem short_weighted (s z : ℤ) (hs : 1 ≤ s) (C : Eis) (h : C ≠ 0) :
    ∃ a b c : Eis, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ C ∣ a+b*(z:Eis)+c*(z:Eis)^2 ∧
      ∃ T : ℤ, 0 < T ∧ T^6 ≤ C.norm ∧ (|a.re| ≤ 2*s*T ∧ |a.im| ≤ 2*s*T) ∧
        (|b.re| ≤ T ∧ |b.im| ≤ T) ∧ (s*|c.re| ≤ T ∧ s*|c.im| ≤ T) := by
  have pos := EisensteinResidual.norm_pos h
  obtain ⟨t,ht,hl,hu⟩ := root 6 C.norm.natAbs (by decide) (by omega)
  let k := s.toNat
  have hk : 0 < k := by unfold k; omega
  have hk' : (k:ℤ) = s := Int.toNat_of_nonneg (by omega)
  let r := k*(t+1)-1
  have hr : r+1=k*(t+1) := Nat.sub_add_cancel (Nat.mul_pos hk (by omega))
  have size : C.norm.natAbs < ((r+1)*(t+1)*(t/k+1))^2 := by
    have e : t+1 ≤ k*(t/k+1) := Nat.lt_mul_div_succ t hk
    apply hu.trans_le
    rw [hr, show (t+1)^6 = ((t+1)^2*(t+1))^2 by ring]
    apply Nat.pow_le_pow_left
    calc
      _ ≤ (t+1)^2*(k*(t/k+1)) := Nat.mul_le_mul_left _ e
      _ = _ := by ring
  obtain ⟨a,b,c,hne,hd,ha,hb,hc⟩ := short_box z C h r t (t/k) size
  have first : (r:ℤ) ≤ 2*s*t := by
    rw [← hk']
    have bnd : r ≤ 2*k*t := calc
      r ≤ k*(t+1) := by omega
      _ ≤ k*(2*t) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
    exact_mod_cast bnd
  have last : s*((t/k:ℕ):ℤ) ≤ (t:ℤ) := by
    rw [← hk']
    exact_mod_cast Nat.mul_div_le t k
  refine ⟨a,b,c,hne,hd,t,by omega,?_,⟨ha.1.trans first,ha.2.trans first⟩,hb,?_,?_⟩
  · have hh : (t:ℤ)^6 ≤ (C.norm.natAbs:ℤ) := by exact_mod_cast hl
    rwa [Int.natCast_natAbs, abs_of_pos pos] at hh
  · exact (mul_le_mul_of_nonneg_left hc.1 (by omega : 0 ≤ s)).trans last
  · exact (mul_le_mul_of_nonneg_left hc.2 (by omega : 0 ≤ s)).trans last

theorem scale_exists (m : ℤ) (hm : 1 ≤ m) : ∃ s : ℤ, 1 ≤ s ∧ m ≤ s^3 ∧ s^3 ≤ 8*m := by
  obtain ⟨t,ht,hl,hu⟩ := root 3 m.toNat (by decide) (by omega)
  have ub : (t+1)^3 ≤ 8*m.toNat := calc
    _ ≤ (2*t)^3 := Nat.pow_le_pow_left (by omega) _
    _ = 8*t^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hl
  have eq : (m.toNat:ℤ) = m := Int.toNat_of_nonneg (by omega)
  refine ⟨((t+1:ℕ):ℤ),by omega,?_,?_⟩
  · rw [← eq]
    exact_mod_cast hu.le
  · rw [← eq]
    exact_mod_cast ub

#print axioms short
#print axioms short_weighted
#print axioms scale_exists

end ThreeCubesResearch.NormGrid

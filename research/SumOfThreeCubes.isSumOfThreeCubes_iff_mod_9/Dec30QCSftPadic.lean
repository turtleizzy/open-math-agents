import Dec30QCSftLocal
import Mathlib.NumberTheory.Padics.ProperSpace

/-! Compactness converts unrelated finite witnesses into a single integral p-adic pair. -/
namespace ThreeCubesResearch.QC

namespace Sft

open CubicPath PrimeDenominatorForms CubicValueCRT

variable {n b k m t s : ℤ} {p : ℕ}

theorem Admits.padic (h : Admits k n) (p : ℕ) [Fact p.Prime] :
    ∃ t s : ℤ_[p], G (k:ℤ_[p]) t s=(n:ℤ_[p]) := by
  let D : ℤ_[p] × ℤ_[p] → ℤ_[p] := fun v => (n:ℤ_[p])-G (k:ℤ_[p]) v.1 v.2
  let S : ℕ → Set (ℤ_[p] × ℤ_[p]) := fun i => {v | (p:ℤ_[p])^i ∣ D v}
  have closed (i : ℕ) : IsClosed (S i) := by
    have e : S i = {v | ‖D v‖ ≤ (p:ℝ)^(-(i:ℤ))} := by
      ext v
      exact (by rw [PadicInt.norm_le_pow_iff_mem_span_pow,Ideal.mem_span_singleton] :
        (p:ℤ_[p])^i ∣ D v ↔ ‖D v‖ ≤ (p:ℝ)^(-(i:ℤ)))
    rw [e]
    exact isClosed_le (by unfold D G; fun_prop) continuous_const
  have dec (i : ℕ) : S (i+1) ⊆ S i := fun _ h =>
    (pow_dvd_pow _ (Nat.le_succ i)).trans h
  have non (i : ℕ) : (S i).Nonempty := by
    obtain ⟨x,y,d⟩ := h (p^i) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [val,Nat.cast_pow] at d
    have v := (PadicInt.pow_p_dvd_int_iff (p:=p) i (n-G k x y)).mpr d
    unfold G at v
    push_cast at v
    exact ⟨((x:ℤ_[p]),(y:ℤ_[p])),v⟩
  obtain ⟨v,hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S dec non (closed 0).isCompact closed
  have a : D v=0 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro i
    rw [map_zero,←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
    exact Set.mem_iInter.mp hv i
  exact ⟨v.1,v.2,(sub_eq_zero.mp a).symm⟩

#print axioms Admits.padic

end Sft

end ThreeCubesResearch.QC

import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms

namespace ThreeCubesResearch.FixedGrid

open PadicInt

variable {p : ℕ} [hp : Fact p.Prime] {I : Type} [Fintype I]

private theorem fiber_closed (k : ℕ) (a : ZMod (p^k)) :
    IsClosed {x : ℤ_[p] | toZModPow k x=a} := by
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective a
  have s : {x : ℤ_[p] | toZModPow k x=(b:ZMod (p^k))} =
      {x : ℤ_[p] | ‖x-b‖ ≤ (p:ℝ)^(-(k:ℤ))} := by
    ext x
    simp only [Set.mem_ofPred_eq,norm_le_pow_iff_mem_span_pow,←ker_toZModPow,
      RingHom.mem_ker,map_sub,map_intCast,sub_eq_zero]
  rw [s]
  exact isClosed_le (continuous_id.sub continuous_const).norm continuous_const

private theorem partial_closed (k : ℕ) (G : (I → ZMod (p^k)) → Prop) :
    IsClosed {x : I → ℤ_[p] | G (fun i => toZModPow k (x i))} := by
  classical
  have e : {x : I → ℤ_[p] | G (fun i => toZModPow k (x i))} =
      ⋃ y : {y : I → ZMod (p^k) // G y}, ⋂ i : I,
        {x : I → ℤ_[p] | toZModPow k (x i)=y.val i} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter]
    constructor
    · exact fun h => ⟨⟨_,h⟩,fun _ => rfl⟩
    rintro ⟨y,h⟩
    exact (show (fun i => toZModPow k (x i))=y.val from funext h).symm ▸ y.property
  rw [e]
  apply isClosed_iUnion_of_finite
  intro y
  apply isClosed_iInter
  intro i
  have u : Continuous (fun x : I → ℤ_[p] => x i) := continuous_apply i
  exact (fiber_closed k (y.val i)).preimage u

theorem compatible (G : ∀ k : ℕ, (I → ZMod (p^k)) → Prop) (h : ∀ k, ∃ x, G k x)
    (step : ∀ k x, G (k+1) x →
      G k (fun i => ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p^k)) (x i))) :
    ∃ x : I → ℤ_[p], ∀ k, G k (fun i => toZModPow k (x i)) := by
  let t (k : ℕ) := {x : I → ℤ_[p] | G k (fun i => toZModPow k (x i))}
  have c (k : ℕ) : IsClosed (t k) := partial_closed k (G k)
  have n (k : ℕ) : (t k).Nonempty := by
    obtain ⟨y,u⟩ := h k
    refine ⟨fun i => ((y i).val:ℤ_[p]),?_⟩
    simpa [t] using u
  have d (k : ℕ) : t (k+1) ⊆ t k := by
    intro x hx
    have w := step k (fun i => toZModPow (k+1) (x i)) hx
    simpa [t] using w
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t d n (c 0).isCompact c
  exact ⟨x,Set.mem_iInter.mp hx⟩

#print axioms compatible

end ThreeCubesResearch.FixedGrid

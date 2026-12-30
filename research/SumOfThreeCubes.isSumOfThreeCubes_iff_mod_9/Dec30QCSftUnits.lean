import Dec30QCSftConfig
import Dec30QCSftHessian

/-! Represent all required unit residues outside three. -/
namespace ThreeCubesResearch.QC

namespace Sft

open CubicPath PrimeDenominatorForms CubicValueCRT

variable {n b k m t s : ℤ} {p : ℕ}

theorem field (h : ∃ t s : ZMod p, G (k:ZMod p) t s=(n:ZMod p)) :
    Represents (C k) n p := by
  obtain ⟨t,s,h⟩ := h
  obtain ⟨x,hx⟩ := ZMod.intCast_surjective t
  obtain ⟨y,hy⟩ := ZMod.intCast_surjective s
  refine ⟨x,y,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  rw [val]
  unfold G
  push_cast
  rw [hx,hy,sub_eq_zero]
  exact h.symm

theorem Rule.extra [Fact p.Prime] (c : Rule n b k) (hn : (n:ZMod p) ≠ 0)
    (hk : (k:ZMod p)=0) : G (k:ZMod p) (-(n:ZMod p)*b) 0 = (n:ZMod p) := by
  have e := congrArg (fun z : ℤ => (z:ZMod p)) c.eq
  push_cast at e
  rw [hk,mul_zero,eq_comm] at e
  have t := (mul_eq_zero.mp e).resolve_left hn
  rw [axis]
  linear_combination -(n:ZMod p)*t

theorem Rule.units (c : Rule n b k) (hp : p.Prime) (h3 : p ≠ 3)
    (hn : IsCoprime (p:ℤ) n) : Represents (C k) n p := by
  let : Fact p.Prime := ⟨hp⟩
  have h : (n:ZMod p) ≠ 0 := ((ZMod.coe_int_isUnit_iff_isCoprime n p).mpr hn).ne_zero
  by_cases hk : (k:ZMod p)=0
  · exact field ⟨_,_,c.extra h hk⟩
  by_cases hi : p%3=2
  · apply CubicValueCRT.inert _ hp hi hn
    change IsCoprime (1:ℤ) (-1)
    exact isCoprime_one_left
  by_cases hs : p=7
  · subst p
    exact field (at_seven k n hk c.seven)
  have hl : 11 ≤ p := by
    by_contra! h'
    interval_cases p <;> contradiction
  exact field (ordinary hl hk h)

#print axioms Rule.extra
#print axioms Rule.units

end Sft

end ThreeCubesResearch.QC

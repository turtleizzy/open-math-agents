import Dec30CubeDetectTotal

/-! A degree-one prime ideal recovers the two required congruences. -/
namespace ThreeCubesResearch.CubeDetect

open NumberField Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section
open Ideal

variable {K : Type} [Field K] [NumberField K] {L p : ℕ} {m : ℤ}
variable [hp : Fact p.Prime]

theorem prime_image (P : Ideal (𝓞 K)) [P.IsMaximal] (h : P.absNorm=p) :
    Nonempty (𝓞 K →+* ZMod p) := by
  let R := 𝓞 K ⧸ P
  let : Field R := Ideal.Quotient.field P
  have a : Nat.card R=p := h
  have v : (p:𝓞 K) ∈ P := h ▸ P.absNorm_mem
  let : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    change (p:𝓞 K ⧸ P)=0
    rw [←map_natCast (Ideal.Quotient.mk P),Ideal.Quotient.eq_zero_iff_mem]
    exact v)
  let : Finite R := Nat.finite_of_card_ne_zero (a.trans_ne hp.out.ne_zero)
  let : Fintype R := Fintype.ofFinite R
  rw [Nat.card_eq_fintype_card] at a
  exact ⟨(ZMod.ringEquiv R a).symm.toRingHom.comp (Ideal.Quotient.mk P)⟩

theorem Chart.pass (c : Chart K L m) (P : Ideal (𝓞 K)) [P.IsMaximal] (h : P.absNorm=p)
    (u : 0< L) (l : L< p) : Pass L m p := by
  obtain ⟨r⟩ := prime_image P h
  have v : (L:ZMod p)≠0 := by
    rw [Ne,CharP.cast_eq_zero_iff (ZMod p) p]
    exact Nat.not_dvd_of_pos_of_lt u l
  have b := primitive_image r v c.ar
  exact ⟨hp.out,(b.pow_eq_one_iff_dvd _).mp
    (ZMod.pow_card_sub_one_eq_one (b.ne_zero u.ne')),r c.b,by rw [←map_pow,c.br,map_intCast]⟩

#print axioms Chart.pass
end

end ThreeCubesResearch.CubeDetect

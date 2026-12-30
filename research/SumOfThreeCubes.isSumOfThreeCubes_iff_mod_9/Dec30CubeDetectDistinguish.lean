import Dec30CubeDetectCommon
import Dec30CubeDetectResidue

/-! Different complex embeddings yield different prime ideals when both binomials split. -/
namespace ThreeCubesResearch.CubeDetect

open NumberField Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section
open Ideal

variable {K : Type} [Field K] [NumberField K] {L p : ℕ} {m : ℤ}
variable [hp : Fact p.Prime] {S : Type} [Field S] [CharP S p]

theorem distinguish (r : IC →+* S) (f g : K →ₐ[ℚ] ℂ)
    (h : over p (r.comp (integralMap f))=over p (r.comp (integralMap g)))
    {x : 𝓞 K} {d : ℕ} (u : d ∣ p-1) (v : x^d=(m:𝓞 K))
    (n : (m:ZMod p)≠0) (a : ∃ y : ZMod p, y^d=m) : f x=g x := by
  have pow (j : K →ₐ[ℚ] ℂ) : integralMap j x ^ d=(m:IC) := by
    rw [←map_pow,v,map_intCast]
  have q := hp.out.one_lt
  have z : 0< d := Nat.pos_of_dvd_of_pos u (by omega)
  have dn : (d:S)≠0 := by
    rw [Ne,CharP.cast_eq_zero_iff S p]
    exact Nat.not_dvd_of_pos_of_lt z ((Nat.le_of_dvd (by omega : 0< p-1) u).trans_lt (by omega))
  obtain ⟨w,k,t⟩ := all_roots (p:=p) (x:=r (integralMap f x)) u
    (by rw [←map_pow,pow,map_intCast]) n a
  have j := agrees _ _ h (x:=x) t
  have e := separate r dn ((pow f).trans (pow g).symm) w j
  exact congrArg (fun c : IC => (c:ℂ)) e

def Pass (L : ℕ) (m : ℤ) (p : ℕ) :=
  Nat.Prime p ∧ L ∣ p-1 ∧ ∃ y : ZMod p, y^3=m

theorem Chart.lower (c : Chart K L m) (i : 3 ∣ L) (n : (m:ZMod p)≠0)
    (h : Pass L m p) :
    Module.finrank ℚ K ≤ Nat.card ((Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) := by
  obtain ⟨T,t,hp',⟨r⟩⟩ := common p
  let P := fun f : K →ₐ[ℚ] ℂ => over p (r.comp (integralMap f))
  have inj : Function.Injective P := by
    intro f g e
    refine c.ext _ _ ?_ (distinguish r _ _ e (i.trans h.2.1) c.br n h.2.2)
    exact distinguish r _ _ e h.2.1 (m:=1) (by simpa using c.ar.pow_eq_one)
      (by simp) ⟨1,by simp⟩
  let : Finite ((Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) :=
    (Algebra.QuasiFinite.finite_primesOver (S:=𝓞 K) (Ideal.span {(p:ℤ)})).to_subtype
  simpa only [Nat.card_eq_fintype_card,AlgHom.card] using Nat.card_le_card_of_injective P inj

#print axioms Chart.lower
end

end ThreeCubesResearch.CubeDetect

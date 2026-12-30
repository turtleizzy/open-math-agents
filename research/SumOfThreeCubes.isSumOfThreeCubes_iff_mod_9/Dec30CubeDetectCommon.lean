import Dec30CubeDetectChart
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.GoingUp

/-! Reduction of all complex integral embeddings in a single residue field. -/
namespace ThreeCubesResearch.CubeDetect

open NumberField Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section
open Ideal

abbrev IC := integralClosure ℤ ℂ

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]

def integralMap (f : K →ₐ[ℚ] ℂ) : 𝓞 K →+* IC :=
  (f.toRingHom.comp (algebraMap (𝓞 K) K)).codRestrict IC fun x =>
    IsIntegral.map (f.restrictScalars ℤ) (show IsIntegral ℤ (x:K) from x.property)

theorem common (p : ℕ) [h : Fact p.Prime] :
    ∃ (S : Type) (_f : Field S) (_p : CharP S p), Nonempty (IC →+* S) := by
  let J := Ideal.span {(p:ℤ)}
  obtain ⟨P,t,o⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=IC) J
  let : Field (IC ⧸ P) := Ideal.Quotient.field P
  refine ⟨IC ⧸ P,inferInstance,(CharP.charP_iff_prime_eq_zero h.out).mpr ?_,
    ⟨Ideal.Quotient.mk P⟩⟩
  have w : (algebraMap ℤ IC) (p:ℤ) ∈ P :=
    (Ideal.mem_of_liesOver P J p).mp (Ideal.subset_span (Set.mem_singleton _))
  simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr w)

variable {S : Type} [Field S] [CharP S p]

def over (p : ℕ) [Fact p.Prime] [CharP S p] (f : 𝓞 K →+* S) :
    (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) :=
  ⟨RingHom.ker f, RingHom.ker_isPrime f, by
    rw [liesOver_iff]
    ext x
    rw [Ideal.mem_span_singleton,Ideal.mem_under,RingHom.mem_ker]
    simp [CharP.intCast_eq_zero_iff S p]⟩

omit [NumberField K] in
theorem agrees (f g : 𝓞 K →+* S) (h : over p f=over p g)
    {x : 𝓞 K} {k : ℕ} (e : (k:S)=f x) : f x=g x := by
  have a : x-k ∈ (over p f).val := by
    change x-k ∈ RingHom.ker f
    rw [RingHom.mem_ker,map_sub,map_natCast,e,sub_self]
  rw [h] at a
  have b := RingHom.mem_ker.mp (show x-k ∈ RingHom.ker g from a)
  rwa [map_sub,map_natCast,e,sub_eq_zero,eq_comm] at b

#print axioms common
#print axioms agrees
end

end ThreeCubesResearch.CubeDetect

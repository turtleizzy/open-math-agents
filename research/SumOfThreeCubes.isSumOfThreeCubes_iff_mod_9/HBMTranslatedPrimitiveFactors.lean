import HBMTranslatedMobiusProduct

/-! Normalized density of a primitive cubic root line, including its exact
Euler correction relative to the unrestricted translated input. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedPrimitiveFactors
open Finset HBMTranslatedMobiusProduct

/-- For a regular norm q prime to M the primitive density changes by one
factor p/(p+1) for each distinct prime divisor of q. -/
theorem relative {q M : ℕ} (qp : 0<q) (cop : M.Coprime q) :
    density q M=density 1 M*(∏ p ∈ q.primeFactors,(p:ℝ)/((p:ℝ)+1)) := by
  classical
  let emb (i : q.primeFactors) : Nat.Primes := ⟨i.val,Nat.prime_of_mem_primeFactors i.2⟩
  let P := q.primeFactors.attach.image emb
  let correction (p : Nat.Primes) : ℝ := if p.val∣q then (p.val:ℝ)/((p.val:ℝ)+1) else 1
  have inP (p : Nat.Primes) : p∈P ↔ p.val∣q := by
    constructor
    · intro h
      obtain ⟨i,_,e⟩ := mem_image.1 h
      exact (congrArg Subtype.val e) ▸ Nat.dvd_of_mem_primeFactors i.property
    · intro h
      let i : q.primeFactors := ⟨p.val,Nat.mem_primeFactors.2 ⟨p.property,h,qp.ne'⟩⟩
      exact mem_image.2 ⟨i,mem_attach _ _,Subtype.ext rfl⟩
  have local_eq (p : Nat.Primes) : factor 1 M p.val*correction p=factor q M p.val := by
    have p1 : ¬p.val∣1 := fun h => p.property.ne_one (Nat.dvd_one.1 h)
    have pr : (1:ℝ)<p.val := by exact_mod_cast p.property.one_lt
    have nz : (p.val:ℝ)≠0 := by linarith
    by_cases hq : p.val∣q
    · have hm : ¬p.val∣M := fun h => (p.property.not_dvd_one ((cop.gcd_eq_one ▸ Nat.dvd_gcd h hq : p.val∣1)))
      simp only [factor,correction,if_neg hm,if_neg p1,if_pos hq]
      field_simp
      ring
    · simp [correction,hq,factor,p1]
  have finite : HasProd correction (∏ p ∈ P,correction p) := hasProd_prod_of_ne_finset_one
    (fun p hp => if_neg (fun h => hp ((inP p).2 h)))
  have eq := ((euler M (q:=1) (by decide)).mul finite).unique
    (show HasProd (fun p : Nat.Primes => factor 1 M p.val*correction p) (density q M) by
      simpa only [local_eq] using euler M qp)
  rw [←eq]
  congr 1
  have inj : Function.Injective emb := fun _ _ h => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)
  unfold P
  rw [prod_image (g:=emb) (fun _ _ _ _ h => inj h),←prod_attach q.primeFactors]
  apply prod_congr rfl
  intro i _
  exact if_pos (Nat.dvd_of_mem_primeFactors i.property)
#print axioms relative
end ThreeCubesResearch.HBMTranslatedPrimitiveFactors

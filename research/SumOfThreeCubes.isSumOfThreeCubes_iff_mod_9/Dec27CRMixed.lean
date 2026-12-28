import Dec27CRMixedIrred
import Dec27CRMixedCRT

/-! Every admissible nonzero target has an arithmetic progression of irreducible
monic binary sections with coprime arbitrarily large inputs modulo every modulus. -/
namespace ThreeCubesResearch.CRMixed
open SumOfThreeCubes

variable {b n : ℤ}

def Covers (n b : ℤ) : Prop :=
  ∀ M : ℕ, 0<M → ∀ H : ℤ, ∃ m s : ℤ, H < m ∧ H < s ∧ IsCoprime m s ∧
    F b m s ≡ n [ZMOD M] ∧
    F b m s=(X b m s)^3+(Y b m s)^3+(Z b m s)^3 ∧
    Compress.Primitive (X b m s) (Y b m s) (Z b m s)

theorem Covers.necessary (h : Covers n b) : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  obtain ⟨m,s,_,_,_,e,g,_⟩ := h 9 (by decide) 0
  have t := mod_9_of_isSumOfThreeCubes (F b m s) ⟨_,_,_,g⟩
  exact fun v => t (v.imp (Int.ModEq.trans e) (Int.ModEq.trans e))

theorem Plan.covers_iff (h : Plan n b) :
    Covers n b ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  refine ⟨Covers.necessary,?_⟩
  intro ok M hm H
  have pairs : LocalPairs (F b) n := by
    intro p hp k
    obtain ⟨m,s,e,d⟩ := h.local_at ok p hp (k+1)
    refine ⟨m,s,e.of_dvd (pow_dvd_pow _ (by omega)),?_⟩
    intro dm ds
    have pin : (p:ℤ)∣F b m s :=
      dvd_add (dvd_add (dvd_pow dm (by decide))
        (dvd_mul_of_dvd_right (dvd_pow ds (by decide)) _))
        (dvd_mul_of_dvd_right (dvd_pow ds (by decide)) _)
    have dv := (e.of_dvd (dvd_pow_self _ (by omega))).dvd
    exact d (by simpa using dvd_add pin dv) ds
  obtain ⟨m,s,hm,hs,cp,e⟩ := pairs.combine (fun e f => move e f) M hm H
  exact ⟨m,s,hm,hs,cp,e,image h.odd m s,primitive _ cp⟩

theorem irreducible_progression (hn : n≠0) :
    ∃ x P : ℤ, 1<x ∧ 0<P ∧ ∀ i : ℕ, Odd (x+P*i) ∧ Irreducible (cubic (x+P*i)) ∧
      (Covers n (x+P*i) ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) := by
  obtain ⟨x,P,hx,hp,h⟩ := progression hn
  refine ⟨x,P,hx,hp,?_⟩
  intro i
  have t := h i
  exact ⟨t.odd,irreducible t.odd (lt_add_of_lt_of_nonneg hx (by positivity)),t.covers_iff⟩

theorem zero_plan : Plan 0 1 := by
  refine ⟨⟨0,by decide⟩,fun _ => by decide,fun h => (h (by decide)).elim,
    fun _ => Int.ModEq.refl _,fun h => (h (by decide)).elim,?_⟩
  exact fun _ _ _ _ => Int.ModEq.refl _

theorem all (n : ℤ) :
    (∃ b : ℤ, Odd b ∧ Covers n b) ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  refine ⟨fun ⟨_,_,h⟩ => h.necessary,?_⟩
  intro ok
  by_cases hn : n=0
  · subst n
    exact ⟨1,zero_plan.odd,zero_plan.covers_iff.mpr ok⟩
  obtain ⟨x,P,_,_,h⟩ := progression hn
  exact ⟨_,(h 0).odd,(h 0).covers_iff.mpr ok⟩

#print axioms represents
#print axioms Plan.covers_iff
#print axioms irreducible_progression
#print axioms all
end ThreeCubesResearch.CRMixed

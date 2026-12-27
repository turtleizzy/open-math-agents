import Dec27NinthExclude

/-! A weak second norm or partial trace divisibility removes all rational denominators. -/
namespace ThreeCubesResearch.Ninth
open SumOfThreeCubes

variable {n d x y z : ℤ}

theorem Source.detect (h : Source n d x y z)
    (g : ∀ p : ℕ, p.Prime → (p:ℤ)∣d → (p:ℤ)∣gap x y z)
    (a : d∣left x y z ∨ d^2∣cyclo y z x ∨ d∣gap y z x) : d=1 := by
  by_contra hne
  have hn := h.pos
  obtain ⟨q,hq,hqe⟩ := Int.exists_prime_and_dvd (show d.natAbs≠1 by omega)
  have hp := Int.prime_iff_natAbs_prime.mp hq
  have hd : (q.natAbs:ℤ)∣d := by simpa using hqe
  obtain ⟨ht,hg⟩ := h.exclude hp hd (g _ hp hd)
  rcases a with e|e|e
  · exact ht (hd.trans e)
  · have h' : Source n d y z x := ⟨hn,by linear_combination h.level,
      fun p hp hd hy hz hx => h.prim p hp hd hx hy hz⟩
    exact hg (h'.constraint e hp hd)
  · exact hg (hd.trans e)

theorem Source.double (h : Source n d x y z)
    (g : d^2∣cyclo x y z) (g' : d^2∣cyclo y z x) : d=1 :=
  h.detect (fun _ => h.constraint g) (.inr (.inl g'))

theorem Source.partial_trace (h : Source n d x y z)
    (g : d∣gap x y z) (t : d∣left x y z) : d=1 :=
  h.detect (fun _ _ hd => hd.trans g) (.inl t)

theorem criterion (n : ℤ) : IsSumOfThreeCubes n ↔
    ∃ d x y z : ℤ, Source n d x y z ∧ d^2∣cyclo x y z ∧ d^2∣cyclo y z x := by
  constructor
  · rintro ⟨x,y,z,e⟩
    refine ⟨1,x,y,z,⟨by decide,by simpa using e.symm,?_⟩,by simp,by simp⟩
    intro p hp hd
    exact False.elim ((Nat.prime_iff_prime_int.mp hp).not_dvd_one hd)
  rintro ⟨d,x,y,z,h,g,g'⟩
  refine ⟨x,y,z,?_⟩
  simpa [h.double g g'] using h.level.symm

#print axioms Source.partial_trace
#print axioms criterion

end ThreeCubesResearch.Ninth

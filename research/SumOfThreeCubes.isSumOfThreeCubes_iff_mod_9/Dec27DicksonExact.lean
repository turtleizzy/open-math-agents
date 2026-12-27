import Dec27DicksonGap
import LocalSolutions

/-! Relation to the signed theorem in Formal Conjectures. -/

namespace ThreeCubesResearch.Dickson
open SumOfThreeCubes TotalSumSpectralStrip
variable {n m S x y z : ℤ}

theorem Row.decode (h : Row n m S x y z)
    (hs : |x+y+z-2*S| < |m|) : IsSumOfThreeCubes n :=
  ⟨S-x,S-y,S-z,(h.short hs).symm⟩

theorem Row.admissible (h : Row n m S x y z) :
    ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  apply (LocalSolutions.padic_iff n).mp
  intro p hp
  obtain ⟨a,b,e⟩ := h.localSol p
  exact ⟨a,b,S-a-b,e.symm⟩

theorem iff_relative (hn : n≠0) :
    (∀ m : ℤ, m≠0 → ∀ K D : ℤ, 0<D → ∃ S x y z : ℤ,
      K < |S| ∧ Row n m S x y z ∧ 0 < |x+y+z-2*S| ∧ D*|x+y+z-2*S| < |S|) ↔
    ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,_,row,_⟩ := h 1 one_ne_zero 0 1 one_pos
    exact row.admissible
  intro a m hm K D hd
  unfold Int.ModEq at a
  exact relative hn (by omega) (by omega) hm K D hd

theorem of_witness (h : IsSumOfThreeCubes n) (m : ℤ) :
    ∃ S x y z : ℤ, Row n m S x y z ∧ x+y+z=2*S := by
  obtain ⟨a,b,c,e⟩ := h
  let s := a+b+c
  have sum : (s-a)+(s-b)+(s-c)=2*s := by unfold s;ring
  refine ⟨s,s-a,s-b,s-c,⟨?_,by rw [sum],?_⟩,sum⟩
  · rw [e];unfold s;ring
  · intro p hp
    refine ⟨a,b,?_⟩
    unfold cubic s
    rw [e]
    push_cast
    ring

theorem exact_iff (n : ℤ) :
    IsSumOfThreeCubes n ↔
      ∃ m S x y z : ℤ, Row n m S x y z ∧ |x+y+z-2*S| < |m| := by
  constructor
  · intro h
    obtain ⟨S,x,y,z,row,eq⟩ := of_witness h 1
    exact ⟨1,S,x,y,z,row,by simp [eq]⟩
  rintro ⟨m,S,x,y,z,row,hs⟩
  exact row.decode hs

#print axioms iff_relative
#print axioms exact_iff
end ThreeCubesResearch.Dickson

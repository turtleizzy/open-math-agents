import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.ZMod.Basic

/-! Exact CRT multiplicativity and the uniform dimension-three local bound for binary cubics. -/
namespace ThreeCubesResearch.SquarefreeCubicDensities
open Finset Polynomial

def value {R : Type*} [CommRing R] (a b c d : ℤ) (x y : R) :=
  (a:R)*x^3+(b:R)*x^2*y+(c:R)*x*y^2+(d:R)*y^3

def roots (q : ℕ) [NeZero q] (a b c d : ℤ) :=
  (univ : Finset (ZMod q × ZMod q)).filter (fun z => value a b c d z.1 z.2=0)

theorem multiplicative (a b c d : ℤ) {m n : ℕ} [NeZero m] [NeZero n] (cop : m.Coprime n) :
    (roots (m*n) a b c d).card=(roots m a b c d).card*(roots n a b c d).card := by
  classical
  let cr := ZMod.chineseRemainder cop
  let E := (cr.toEquiv.prodCongr cr.toEquiv).trans (Equiv.prodProdProdComm _ _ _ _)
  have h (z : ZMod (m*n)×ZMod (m*n)) :
      E z∈(roots m a b c d ×ˢ roots n a b c d) ↔ z∈roots (m*n) a b c d := by
    simp only [roots,mem_product,mem_filter,mem_univ,true_and]
    rw [←cr.injective.eq_iff, map_zero]
    change value a b c d (cr z.1).1 (cr z.2).1=0 ∧ value a b c d (cr z.1).2 (cr z.2).2=0 ↔ _
    simp [value,Prod.ext_iff]
  have image : (roots (m*n) a b c d).map E.toEmbedding=(roots m a b c d ×ˢ roots n a b c d) := by
    ext r;constructor
    · intro hr;obtain ⟨z,hz,rfl⟩ := mem_map.mp hr;exact (h z).mpr hz
    · intro hr;refine mem_map.mpr ⟨E.symm r,(h _).mp ?_,E.apply_symm_apply _⟩
      simpa using hr
  rw [←card_map E.toEmbedding,image,card_product]

private theorem leading_bound (a b c d : ℤ) (p : ℕ) [Fact p.Prime] (ha : (a:ZMod p)≠0) :
    (roots p a b c d).card≤3*p := by
  classical
  have fiber (s : ZMod p) : ((roots p a b c d).filter (fun z => z.2=s)).card≤3 := by
    let f : (ZMod p)[X] := C (a:ZMod p)*X^3+C ((b:ZMod p)*s)*X^2+C ((c:ZMod p)*s^2)*X+C ((d:ZMod p)*s^3)
    have deg : f.natDegree=3 := by dsimp [f];compute_degree!
    have nz : f≠0 := by intro h;simp [h] at deg
    apply le_trans (b:=f.roots.toFinset.card)
    · apply card_le_card_of_injOn Prod.fst
      · rintro ⟨x,y⟩ h
        obtain ⟨root,rfl⟩ := mem_filter.mp h
        apply Multiset.mem_toFinset.mpr
        apply (mem_roots nz).mpr
        have eq := (mem_filter.mp root).2
        dsimp [value] at eq
        simp [IsRoot,f];linear_combination eq
      · rintro ⟨x,y⟩ h ⟨u,v⟩ k same
        obtain ⟨_,hy⟩ := mem_filter.mp h
        obtain ⟨_,hv⟩ := mem_filter.mp k
        exact Prod.ext same (hy.trans hv.symm)
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq deg)
  calc _ = ∑z:ZMod p,((roots p a b c d).filter (fun w => w.2=z)).card := card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
       _ ≤ ∑_z:ZMod p,3 := sum_le_sum (fun z _ => fiber z)
       _ = _ := by simp [Nat.mul_comm]

theorem local_bound (a b c d : ℤ) (p : ℕ) [Fact p.Prime] (cop : IsCoprime a d) :
    (roots p a b c d).card≤3*p ∧ (roots p a b c d).card<p^2 := by
  classical
  have swapped : (roots p a b c d).map (Equiv.prodComm _ _).toEmbedding=roots p d c b a := by
    ext z; simp only [roots,mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨x,y⟩,h,rfl⟩; dsimp [value] at *;linear_combination h
    · intro h;refine ⟨(z.2,z.1),?_,rfl⟩;dsimp [value] at *;linear_combination h
  have strict (u v w z : ℤ) (hu : (u:ZMod p)≠0) : (roots p u v w z).card<p^2 := by
    have ne : ((1,0) : ZMod p × ZMod p)∉roots p u v w z := by
      intro hh;apply hu;simpa [value] using (mem_filter.mp hh).2
    have lt := card_lt_card (Finset.ssubset_univ_iff.mpr (show roots p u v w z≠univ from fun eq => ne (eq ▸ mem_univ _)))
    simpa [pow_two] using lt
  by_cases ha : (a:ZMod p)=0
  · have hd : (d:ZMod p)≠0 := by
      obtain ⟨u,v,h⟩ := cop
      intro dz;have e := congrArg (Int.castRingHom (ZMod p)) h
      simpa [ha,dz] using e
    rw [←card_map (Equiv.prodComm _ _).toEmbedding,swapped]
    exact ⟨leading_bound d c b a p hd,strict d c b a hd⟩
  · exact ⟨leading_bound a b c d p ha,strict a b c d ha⟩

#print axioms multiplicative
#print axioms local_bound
end ThreeCubesResearch.SquarefreeCubicDensities

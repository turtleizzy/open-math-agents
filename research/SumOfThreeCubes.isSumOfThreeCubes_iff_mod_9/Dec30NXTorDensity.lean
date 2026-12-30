import Dec30NXTorGrid

/-! The ratios of primitive integral points are Zariski dense even after imposing a symmetric congruence condition met at one mixed-sign point. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Toric

variable {n a b c d : ℤ} {P : Test}

noncomputable def testPoly (f : Polynomial ℚ[X]) (s r : ℚ) :=
  (f.map (Polynomial.evalRingHom s)).eval r

theorem Grid.dense (g : Grid n P) (f : Polynomial ℚ[X]) (hf : f≠0) :
    ∃ A B C D, Mixed n A B C D ∧ P A B C D ∧ A*D<0 ∧
      testPoly f (rat D C) (rat D A)≠0 := by
  obtain ⟨i,hi⟩ : ∃ i, f.coeff i≠0 := by
    by_contra! h
    exact hf (Polynomial.ext (fun i => by rw [h,coeff_zero]))
  obtain ⟨s,hs,_,inner⟩ := g (f.coeff i).roots.toFinset
  let F := f.map (evalRingHom s)
  have fn : F≠0 := by
    intro z
    have h : F.coeff i=0 := by rw [z,coeff_zero]
    rw [show F=f.map (evalRingHom s) by rfl,coeff_map] at h
    exact hs (Multiset.mem_toFinset.mpr ((mem_roots hi).mpr h))
  obtain ⟨r,hr,_,A,B,C,D,p,q,hA,hC,hR⟩ := inner F.roots.toFinset
  refine ⟨A,B,C,D,p,q,hA,?_⟩
  rw [hC,hR]
  exact fun e => hr (Multiset.mem_toFinset.mpr ((mem_roots fn).mpr e))

theorem dense (hn : n≠0) (f : Polynomial ℚ[X]) (hf : f≠0) :
    ∃ A B C D, Mixed n A B C D ∧ A*D<0 ∧ testPoly f (rat D C) (rat D A)≠0 := by
  obtain ⟨A,B,C,D,p,_,hA,hf⟩ := (grid hn).dense f hf
  exact ⟨A,B,C,D,p,hA,hf⟩

theorem Mixed.cubes (p : Mixed n a b c d) {w : ℚ}
    (h : rat d c=rat d a*w^3) : ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  obtain ⟨an,_,cn⟩ := p.row.nz p.dn
  have dn := p.dn
  have e : Row n a c b d := ⟨by linear_combination p.row.level,by linear_combination p.row.cube⟩
  obtain ⟨i,j,k,f⟩ := p.pr
  have q : Primitive a c b := ⟨i,k,j,by linear_combination f⟩
  refine e.solve dn q ⟨w,?_⟩
  unfold rat at h
  field_simp at h
  linear_combination h

#print axioms Grid.dense
#print axioms dense
#print axioms Mixed.cubes
end Toric

end ThreeCubesResearch.NX

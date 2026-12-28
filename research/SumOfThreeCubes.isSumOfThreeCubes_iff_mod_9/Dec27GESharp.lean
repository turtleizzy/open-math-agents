import Dec27GESharpHeight

/-! Near a flex of the Eisenstein factorization the error can be
smaller than a constant times the fourth root of the level coordinate. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit.Sharp

variable {H n : ℤ}

private theorem positive (hn : 3≤n) (hh : 0≤H) :
    ∃ X Y Z d E : ℤ,
      Y^3-n=d*(X^2-X*Z+Z^2) ∧ E=X+Z-d ∧ E=3*(X-Y) ∧
      H< |E| ∧ |E|^4<2000*|Y| ∧ H*|Z|^3< |Y|^2 := by
  obtain ⟨r,u,p,Y,eq,q,neg,tall,order⟩ :=
    seed hn (by nlinarith : 0≤n^2+600*(H+1))
  refine ⟨Y+p,Y,p-u,Y-u-p,3*p,?_,by ring,by ring,height hn hh q neg tall order eq⟩
  linear_combination -eq

theorem fourth (hn : 3≤|n|) (hh : 0≤H) :
    ∃ X Y Z d E : ℤ,
      Y^3-n=d*(X^2-X*Z+Z^2) ∧ E=X+Z-d ∧ E=3*(X-Y) ∧
      H< |E| ∧ |E|^4<2000*|Y| ∧ H*|Z|^3< |Y|^2 := by
  rcases le_abs.mp hn with f|f
  · exact positive f hh
  obtain ⟨X,Y,Z,d,E,lev,add,sub,tail⟩ := positive (by omega : 3≤ -n) hh
  refine ⟨-X,-Y,-Z,-d,-E,?_,?_,?_,by simpa only [abs_neg] using tail⟩
  · linear_combination -lev
  · linear_combination -add
  · linear_combination -sub

#print axioms fourth
end ThreeCubesResearch.GURec.State.Shift.Orbit.Sharp

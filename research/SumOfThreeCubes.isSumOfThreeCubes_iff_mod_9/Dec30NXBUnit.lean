import Dec30NXBSign

/-! Primitivity controls the units, including the even levels. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Binary

variable {w u v e x y : ℤ}

theorem lift_coprime {z t c d : ℤ} (i : IsCoprime x z) (j : IsCoprime t w)
    (h : t*z=c*x+d*w) : IsCoprime x w := by
  obtain ⟨p,q,k⟩ := i
  obtain ⟨s,r,l⟩ := j
  exact ⟨p*s*t+q*s*c,r+q*s*d,by linear_combination s*t*k+l-q*s*h⟩

theorem Pair.coprime (p : Pair w u v e x y) (i : IsCoprime 5 w) :
    IsCoprime (A u e x) w ∧ IsCoprime (e*v*y^2) w ∧ IsCoprime (C e x y) w := by
  have l : IsCoprime (1:ℤ) w := ⟨1,0,by ring⟩
  have b : IsCoprime u w ∧ IsCoprime v w ∧ IsCoprime e w := by
    rcases p.par with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨l,i,l⟩
    exact ⟨i,l,l.neg_left⟩
  obtain ⟨cu,cv,ce⟩ := b
  have o : IsCoprime x 2 := ⟨1,-(x/2),by have := p.odd;omega⟩
  have o' : IsCoprime x 8 := by simpa using o.pow_right (n:=3)
  have k := p.eq
  unfold value at k
  have a : IsCoprime x w := lift_coprime (o'.mul_right p.p.pow_right) cv
    (z:=8*y^2) (c:=25*y-u*x) (d:=e*3) (by linear_combination k)
  have j : IsCoprime y w := lift_coprime p.p.symm.pow_right cu
    (z:=x^2) (c:=25*x-8*v*y) (d:=e*3) (by linear_combination k)
  have h : IsCoprime (-25) w := by simpa using (i.pow_left (m:=2)).neg_left
  exact ⟨(ce.mul_left cu).mul_left a.pow_left,(ce.mul_left cv).mul_left j.pow_left,
    ((ce.mul_left h).mul_left a).mul_left j⟩

structure Split (w : ℤ) : Prop where
  cls : w%9=4
  five : IsCoprime 5 w
  sq : ∃ r : ℤ, 4*(3*w)∣r^2-465
  phi : ¬3∣w.natAbs.totient

theorem Split.tri (i : Split w) : IsCoprime 3 w :=
  ⟨-(w/3),1,by have := i.cls;omega⟩

theorem Split.local (i : Split w) (c : IsCoprime x w) : Local w x := by
  obtain ⟨u,a,b⟩ := Six.every_unit i.phi c
  exact away_cube a b i.tri

#print axioms Pair.coprime
#print axioms Split.local
end Toric.Binary

end ThreeCubesResearch.NX

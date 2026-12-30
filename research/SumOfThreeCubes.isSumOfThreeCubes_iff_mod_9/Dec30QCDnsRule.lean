import Dec30QCDnsForm

/-! A congruence transports all ramified prime witnesses at once. -/
namespace ThreeCubesResearch.QC

namespace Dns

open CubicPath PrimeDenominatorForms CubicValueCRT Spl

variable {n i j h k u v w a b c d s t : ℤ} {p M : ℕ}

def base (n : ℤ) := 630*n^2

structure Chosen (n i j : ℤ) : Prop where
  nonzero : n ≠ 0
  den : ∃ w : ℤ, j=(1+n^2*w^3)^3
  num : ∃ u v : ℤ, IsCoprime u v ∧ 3*i=n*(u^3+n^2*v^3)
  cop : IsCoprime i j
  close : ∃ k : ℤ, Sft.Admits k n ∧ i ≡ k [ZMOD base n]
  one : j ≡ 1 [ZMOD base n]

theorem adjust (f : i ≡ k [ZMOD a]) (g : j ≡ 1 [ZMOD a]) (h s t : ℤ) :
    F i j h s (t-h*s) ≡ Sft.G k t s [ZMOD a] := by
  have e : h*s+j*(t-h*s) ≡ t [ZMOD a] := by
    simpa using (g.mul_right (t-h*s)).add_left (h*s)
  have x := ((g.mul e).sub_right (2*s)).pow 3
  have y := (((f.sub g).mul e).add_right (2*s)).pow 3
  have z := (((g.sub f).mul e).sub_right s).pow 3
  rw [Sft.formula]
  simpa only [F,one_mul] using (x.add y).add z

theorem Chosen.one_value (c : Chosen n i j) (h : ℤ) :
    ∃ s t w : ℤ, F i j h s t=n*w ∧ 630*n ∣ 1-w := by
  obtain ⟨k,e,f⟩ := c.close
  have a : 0 < base n := by unfold base; have := c.nonzero; positivity
  obtain ⟨x,y,d⟩ := e (base n).natAbs (by omega)
  rw [Sft.val,Int.natCast_natAbs,abs_of_pos a] at d
  obtain ⟨r,g⟩ := Int.modEq_iff_dvd.mp
    ((adjust f c.one h y x).trans (Int.modEq_iff_dvd.mpr d))
  unfold base at g
  exact ⟨y,x-h*y,1-630*n*r,by linear_combination -g,⟨r,by ring⟩⟩

theorem scaleF (i j h s t w : ℤ) : F i j h (w*s) (w*t)=F i j h s t*w^3 := by
  rw [←val,←val]
  unfold value form
  ring

#print axioms adjust
#print axioms Chosen.one_value

end Dns

end ThreeCubesResearch.QC

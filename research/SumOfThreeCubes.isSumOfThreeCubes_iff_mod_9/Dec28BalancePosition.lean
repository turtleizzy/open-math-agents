import Dec28BalanceProduct
import Dec27TransferUnitLift

/-! The numerator of the norm element is congruent to a fixed integer square. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {m n C D r : ℤ} {X Y Z T : Eis}

theorem add_rel (h : Rel m X Y) (k : Rel m Z T) : Rel m (X+Z) (Y+T) :=
  ⟨h.1.add k.1,h.2.add k.2⟩

theorem norm_rel {U V : Vec Eis} (n : ℤ)
    (a : Rel m U.r V.r) (b : Rel m U.s V.s) (c : Rel m U.t V.t) :
    Rel m (N (n:Eis) U) (N (n:Eis) V) := by
  exact (add_rel (add_rel (a.pow 3) ((Rel.refl _).mul (b.pow 3)))
    ((Rel.refl _).mul (c.pow 3))).sub ((((Rel.refl _).mul a).mul b).mul c)

theorem at_zero (n C D : ℤ) (U : Vec ℤ) :
    psi n C D 0 U = ((A n C D ^ 2 : ℤ) : Eis) := by
  have g (x : ℤ) : J x 0 = (x:Eis) := by
    apply QuadraticAlgebra.ext <;> simp [J]
  simp only [psi,block,join,L,sc,zero_mul,
    g,N,A,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_pow]
  ring

theorem move_psi (h : m∣r) (U : Vec ℤ) :
    Rel m (((A n C D)^2 : ℤ):Eis) (psi n C D r U) := by
  have e : (0:ℤ) ≡ r [ZMOD m] := Int.modEq_iff_dvd.mpr (by simpa using h)
  have f {a b c d : ℤ} (p : a ≡ b [ZMOD m]) (q : c ≡ d [ZMOD m]) :
      Rel m (J a c) (J b d) := ⟨p.add q,q.mul_left _⟩
  rw [←at_zero n C D U]
  unfold psi
  apply norm_rel
  · exact f (((e.pow 2).mul_left (3*C)).add_left (C^2)) (e.mul_right _)
  · exact f (Int.ModEq.refl _) (e.mul_right _)
  exact f (Int.ModEq.refl _) (e.mul_right _)

#print axioms at_zero
#print axioms move_psi

end ThreeCubesResearch.CubicBalance

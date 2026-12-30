import Dec30NXAGapRational

/-! Any rational point in the prescribed fiber must have a pole at two. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne DGap

set_option maxHeartbeats 2000000

namespace AGap

variable {a b c d n p u v w : ℤ}

theorem parity (g : IsCoprime a b) (j : 2∣n) (k : ¬2∣d)
    (f : (3*a^2-3*a*b+b^2)*d^3+c^3*b^2=n*b^2*d^3) : ¬2∣c*b := by
  have e := congrArg (Int.cast (R:=ZMod 2)) f
  have i := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mpr j
  have h : (d:ZMod 2)≠0 := fun t => k ((ZMod.intCast_zmod_eq_zero_iff_dvd d 2).mp t)
  have l : (a:ZMod 2)≠0 ∨ (b:ZMod 2)≠0 := by
    by_contra! r
    obtain ⟨y,z,t⟩ := g
    have q := congrArg (Int.cast (R:=ZMod 2)) t
    simp [r.1,r.2] at q
  have t : ∀ x y z d : ZMod 2, d≠0 → (x≠0 ∨ y≠0) →
      (3*x^2-3*x*y+y^2)*d^3+z^3*y^2=0 → z*y≠0 := by decide
  push_cast at e
  rw [i,zero_mul,zero_mul] at e
  intro m
  exact t _ _ _ _ h l e (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr m)

theorem pair_cleared (g : IsCoprime a b) (j : 2∣n) (k : ¬2∣d)
    (f : (3*a^2-3*a*b+b^2)*d^3+c^3*b^2=n*b^2*d^3)
    (l : DyadicNorm.TwoClass p) (o : ¬2∣p) (t : 4*n=1-p^2)
    (e : NormAtTwo.form u v w=p) : False := by
  obtain ⟨r,i⟩ : 2∣p-1 := by omega
  have y : p=2*r+1 := by omega
  have z : n= -r*(r+1) := by rw [y] at t;nlinarith only [t]
  have q : ((r*b+a)*d)^3+(((r+1)*b-a)*d)^3=p*(-(c*b))^3 := by
    rw [y]
    rw [z] at f
    linear_combination (2*r+1)*b*f
  have x := NormAtTwo.cleared l o (by decide : (1:ℤ)≠0) (by simpa using e :
    NormAtTwo.form u v w=p*1^3) q
  exact parity g j k f (dvd_neg.mp x)

#print axioms pair_cleared

end AGap

end ThreeCubesResearch.NX

import Dec30NXCommonAim

/-! A nonzero square discriminant gives unit solutions to the angular condition at all powers. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {p : ℕ} [hp : Fact p.Prime] {B : Eis} {h x : ℤ}

theorem prime_of_cast {z : ℤ} (i : (z:ZMod p)≠0) : IsCoprime z (p:ℤ) :=
  ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mpr i)).symm

theorem cast_of_prime {z : ℤ} (i : IsCoprime z (p:ℤ)) : (z:ZMod p)≠0 :=
  mt (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp
    ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mp i.symm)

theorem finite_aim (u : (2:ZMod p)≠0) (v : (3:ZMod p)≠0)
    (y : ¬EqE p 0 B) {r : ZMod p} (w : r≠0)
    (e : r^2=3*(4*(B.norm:ZMod p)-(h:ZMod p)^2)) (k : ℕ) :
    ∃ R : Eis, IsCoprime R.norm (p:ℤ) ∧ Aim ((p:ℤ)^k) B h R := by
  have j : r^2=((jj B h:ℤ):ZMod p)^2-4*(aa B h:ZMod p)*(cc B h:ZMod p) := by
    rw [e]
    have m := (congrArg (fun t : ℤ => (t:ZMod p)) (discriminant B h)).symm
    push_cast at m
    exact m
  by_cases d : (aa B h:ZMod p)=0
  · have g : IsCoprime (jj B h) (p:ℤ) := by
      apply prime_of_cast
      intro b
      rw [d,b] at j
      exact pow_ne_zero 2 w (by simpa using j)
    obtain ⟨t,l,m⟩ := quad (a:=cc B h) (b:=jj B h) (c:=aa B h) (x:=0)
      (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp d) (by simpa using g) k
    have f : EqE p (⟨0,1⟩:Eis) ⟨t,1⟩ := ⟨l,Int.ModEq.refl _⟩
    refine ⟨⟨t,1⟩,Sync.transfer (by simpa [norm_formula] using
      (isCoprime_one_left (x:=(p:ℤ)))) f,(angular _ _ _ _ _).mpr ?_⟩
    rw [show aa B h*1^2+jj B h*t*1+cc B h*t^2=cc B h*t^2+jj B h*t+aa B h by ring]
    exact m
  obtain ⟨t,b,c,a⟩ := root_unit u d w j (excludes y v)
  let s := t.valMinAbs
  have m : (p:ℤ)∣aa B h*s^2+jj B h*s+cc B h := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [s] using b
  have q : IsCoprime (2*aa B h*s+jj B h) (p:ℤ) := by
    apply prime_of_cast
    simpa [s] using c
  have n : IsCoprime (⟨1,s⟩:Eis).norm (p:ℤ) := by
    apply prime_of_cast
    simpa [s,norm_formula] using a
  obtain ⟨x,i,g⟩ := quad m q k
  have f : EqE p (⟨1,s⟩:Eis) ⟨1,x⟩ := ⟨Int.ModEq.refl _,i⟩
  exact ⟨⟨1,x⟩,Sync.transfer n f,(angular _ _ _ _ _).mpr (by simpa using g)⟩

#print axioms finite_aim

end Common

end ThreeCubesResearch.NX

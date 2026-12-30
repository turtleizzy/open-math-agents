import Dec30NXSolidComp

/-! Recombining arbitrary pairs of residues at the two components. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {a m : ℤ} {X Y : Eis}

theorem Omega.joint (h : Omega m a) (s : comp a X ≡ comp a Y [ZMOD m])
    (t : comp (-1-a) X ≡ comp (-1-a) Y [ZMOD m]) : EqE m X Y := by
  have i : X.im ≡ Y.im [ZMOD m] := by
    apply cancel h.good
    have k (A : Eis) : (2*a+1)*A.im=comp a A-comp (-1-a) A := by unfold comp;ring
    rw [k,k]
    exact s.sub t
  have r := s.sub (i.mul_left a)
  exact ⟨by simpa [comp] using r,i⟩

theorem Omega.section' (h : Omega m a) (x y : ℤ) :
    ∃ X : Eis, x ≡ comp a X [ZMOD m] ∧ y ≡ comp (-1-a) X [ZMOD m] := by
  obtain ⟨s,t⟩ := inverse h.good
  let z := s*(x-y)
  refine ⟨⟨x-a*z,z⟩,by simp [comp,Int.ModEq],?_⟩
  unfold comp
  dsimp only
  rw [show x-a*z+(-1-a)*z=x-(2*a+1)*s*(x-y) by unfold z;ring]
  simpa using (t.mul_right (x-y)).symm.sub_left x

variable {p : ℕ} [hp : Fact p.Prime] {n : ℤ}

theorem has_omega (h : ¬At p n) (k : ℕ) :
    ∃ a : ℤ, Omega ((p:ℤ)^k) a := by
  obtain ⟨s,f,g⟩ := roots h
  have i : ((p:ℤ)∣1*(s.val:ℤ)^2+1*s.val+1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa using f
  have j : IsCoprime (2*1*(s.val:ℤ)+1) (p:ℤ) := by
    apply IsCoprime.symm
    apply (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr
    intro e
    exact g (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr e)
  obtain ⟨a,b,c⟩ := quad i j k
  exact ⟨a,by simpa using c,by simpa using
    (cop_transfer ((b.mul_left (2*1)).add_right 1) j).pow_right (n:=k)⟩

#print axioms Omega.section'
#print axioms has_omega

end Solid

end ThreeCubesResearch.NX

import Dec30NXSolidSplit

/-! Lifting a one-coordinate cubic norm representation over a split component. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {p k : ℕ} [hp : Fact p.Prime] {b n c : ℤ}

theorem lift_axis {x : ZMod p} (e : (c:ZMod p)*x^3=b) (i : ¬(p:ℤ)∣3)
    (u : IsCoprime b (p:ℤ)) (w : k≠0) :
    ∃ y : ℤ, c*y^3 ≡ b [ZMOD (p:ℤ)^k] := by
  have t : c*(x.val:ℤ)^3 ≡ b [ZMOD p] := by
    rw [←ZMod.intCast_eq_intCast_iff]
    simpa using e
  have l := cop_transfer t.symm u
  have v := l.of_mul_left_left
  have s := l.of_mul_left_right
  rw [show (x.val:ℤ)^3=(x.val:ℤ)*x.val^2 by ring] at s
  obtain ⟨r,j⟩ := inverse (v.pow_right (n:=k))
  have h : (x.val:ℤ)^3 ≡ b*r [ZMOD p] := by
    apply cancel v
    rw [mul_left_comm c b]
    exact t.trans (by simpa [mul_assoc] using
      ((j.of_dvd (dvd_pow_self _ w)).symm.mul_left b))
  have q := (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr i
  obtain ⟨y,g⟩ := at_root (Toric.away_cube h.dvd s.of_mul_left_left q.symm) k
  refine ⟨y,(g.mul_left _).trans ?_⟩
  rw [mul_left_comm c]
  simpa using j.mul_left b

theorem triple_axis (h : ¬At p n) (u : IsCoprime b (p:ℤ)) (w : k≠0) :
    ∃ x y z : ℤ, norm3 n x y z ≡ 27*b [ZMOD (p:ℤ)^k] := by
  have z := split h
  have g : ¬(p:ℤ)∣3 := by
    intro t
    have a := Nat.le_of_dvd (by decide : 0<3) (show p∣3 by exact_mod_cast t)
    have l := hp.out.two_le
    omega
  have q := (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mp u.symm
  obtain ⟨x,e|e|e⟩ := axis h (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp q)
  · obtain ⟨y,t⟩ := lift_axis (c:=1) (x:=x) (by simpa using e) g u w
    exact ⟨3*y,0,0,by rw [show norm3 n (3*y) 0 0=27*(1*y^3) by unfold norm3;ring];exact t.mul_left _⟩
  · obtain ⟨y,t⟩ := lift_axis e g u w
    exact ⟨0,3*y,0,by rw [show norm3 n 0 (3*y) 0=27*(n*y^3) by unfold norm3;ring];exact t.mul_left _⟩
  obtain ⟨y,t⟩ := lift_axis (c:=n^2) (x:=x) (by simpa using e) g u w
  exact ⟨0,0,3*y,by rw [show norm3 n 0 0 (3*y)=27*(n^2*y^3) by unfold norm3;ring];exact t.mul_left _⟩

#print axioms lift_axis
#print axioms triple_axis

end Solid

end ThreeCubesResearch.NX

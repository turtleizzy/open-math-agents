import Dec30NXSolidAxis

/-! At every unramified prime, the norm test holds at any integral local point. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {p k : ℕ} [hp : Fact p.Prime] {n z : ℤ} {X : Eis}

theorem comp_int (a n : ℤ) (X : Eis) : comp a ((n:Eis)*X)=n*comp a X := by
  simp [comp]
  ring

theorem image_noncube (h : ¬At p n) (u : IsCoprime X.norm (p:ℤ)) (w : k≠0) :
    Image ((p:ℤ)^k) n X := by
  obtain ⟨a,i⟩ := has_omega h k
  have l := cop_transfer ((i.norm X).symm.of_dvd (dvd_pow_self _ w)) u
  obtain ⟨x,y,z,e⟩ := triple_axis h l.of_mul_left_left w
  obtain ⟨x',y',z',j⟩ := triple_axis h l.of_mul_left_right w
  obtain ⟨A,s,s'⟩ := i.section' x x'
  obtain ⟨B,t,t'⟩ := i.section' y y'
  obtain ⟨C,r,r'⟩ := i.section' z z'
  have side (a x y z : ℤ) (g : Omega ((p:ℤ)^k) a)
      (s : x ≡ comp a A [ZMOD (p:ℤ)^k])
      (t : y ≡ comp a B [ZMOD (p:ℤ)^k])
      (r : z ≡ comp a C [ZMOD (p:ℤ)^k])
      (o : norm3 n x y z ≡ 27*comp a X [ZMOD (p:ℤ)^k]) :
      comp a (27*X) ≡ comp a (norm3 (n:Eis) A B C) [ZMOD (p:ℤ)^k] := by
    rw [show comp a (27*X)=27*comp a X by simpa using comp_int a 27 X]
    apply o.symm.trans
    apply Int.ModEq.trans _ (g.triple A B n C).symm
    unfold norm3
    exact (((s.pow 3).add ((t.pow 3).mul_left _)).add ((r.pow 3).mul_left _)).sub
      (((s.mul_left _).mul t).mul r)
  exact ⟨A,B,C,i.joint (side _ _ _ _ i s t r e) (side _ _ _ _ i.conj s' t' r' j)⟩

theorem image_unit (h : ¬(p:ℤ)∣n) (i : ¬(p:ℤ)∣3) (w : k≠0)
    (e : z^3 ≡ n-X.norm [ZMOD (p:ℤ)^k]) : Image ((p:ℤ)^k) n X := by
  have t := Nat.prime_iff_prime_int.mp hp.out
  by_cases v : At p n
  · exact image_power (lift_at v h i hp.out) (t.coprime_iff_not_dvd.mpr h).symm _ _
  apply image_noncube v _ w
  apply IsCoprime.symm
  apply t.coprime_iff_not_dvd.mpr
  intro b
  have a := e.of_dvd (dvd_pow_self _ w)
  have c : z^3 ≡ n [ZMOD p] := a.trans (by
    simpa using (Int.modEq_zero_iff_dvd.mpr b).sub_left n)
  exact v ⟨z,by simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr c⟩

#print axioms image_unit

end Solid

end ThreeCubesResearch.NX

import Dec27NinthDepth

/-! At squarefree denominators coprime to the level the condition is exactly divisibility by the denominator cubed. -/
namespace ThreeCubesResearch.Ninth
open SumOfThreeCubes

variable {n d x y z : ℤ}

theorem Source.middle (h : Source n d x y z) (hg : d∣gap x y z) : IsCoprime d y := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.coprime_of_dvd
  intro p hp hd hy
  let : Fact p.Prime := ⟨hp⟩
  have a := Int.natCast_dvd.mpr hd
  have vf := h.level
  have f : (p:ℤ)∣x^3+y^3+z^3 := by
    rw [vf]
    exact dvd_mul_of_dvd_right (a.trans (dvd_pow_self _ (by decide : 3≠0))) _
  have c := a.trans hg
  unfold gap at c
  have hf : (x:ZMod p)^3+y^3+z^3=0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr f
  have hc : (y:ZMod p)^2=x*z := sub_eq_zero.mp (by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr c)
  apply (units hf hc ?_).2.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
    (Int.natCast_dvd.mpr hy))
  rintro ⟨u,v,w⟩
  exact h.prim p hp a ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp u)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp v)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp w)

theorem Source.second (h : Source n d x y z) (hs : Squarefree d)
    (g : d^6 ∣ cyclo x y z) : d^2 ∣ gap x y z := by
  obtain ⟨k,hk⟩ := h.first g
  have i := h.depth g
  rw [hk,mul_pow,pow_succ d 2] at i
  have c := (mul_dvd_mul_iff_left (pow_ne_zero 2 h.pos.ne')).mp i
  rw [hk,sq]
  exact mul_dvd_mul_left _ ((hs.dvd_pow_iff_dvd (by decide : 2≠0)).mp c)

theorem Source.high (h : Source n d x y z) (hs : Squarefree d)
    (hc : IsCoprime d n) : d^6 ∣ cyclo x y z ↔ d^3 ∣ gap x y z := by
  constructor
  · intro g
    have hy := h.middle (h.first g)
    have k := (hc.mul_right hy).pow_left (m:=3)
    obtain ⟨u,hu⟩ := h.second hs g
    obtain ⟨v,hv⟩ := h.reduce g
    apply k.dvd_of_dvd_mul_left
    apply (mul_dvd_mul_iff_left (pow_ne_zero 3 h.pos.ne')).mp
    refine ⟨u^3-v,?_⟩
    rw [hu] at hv ⊢
    linear_combination -hv
  rintro ⟨u,hu⟩
  rw [h.relation,hu]
  exact ⟨n^2+3*u*(d^3*u^2-n*y),by ring⟩

#print axioms Source.high

end ThreeCubesResearch.Ninth

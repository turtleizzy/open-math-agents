import Dec30IXRankLift

/-! The two-adic switch in the degree-thirteen family. -/
namespace ThreeCubesResearch.IX.Rank

private theorem odd_square {a : ℤ} (ha : Odd a) :
    ∃ k : ℤ, a^2 = 1+8*k := by
  obtain ⟨b,rfl⟩ := ha
  have h : ∀ u : ZMod 8, (2*u+1)^2-1=0 := by decide +kernel
  have d : (8:ℤ) ∣ (2*b+1)^2-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    push_cast
    exact h b
  obtain ⟨k,hk⟩ := d
  exact ⟨k,by omega⟩

private theorem odd_branch {n t : ℤ} (hn : Odd n) (ht : Odd t) :
    ∃ k : ℤ, q (S n t) = 8*k ∧ Odd k := by
  obtain ⟨a,ha⟩ := odd_square (hn.mul (show Odd (t^3) from ht.pow))
  have h : S n t = 5+8*(-4-27*a) := by
    unfold S
    linear_combination -27*ha
  let w := -4-27*a
  refine ⟨17+44*w+56*w^2, ?_, ⟨8+22*w+28*w^2, by ring⟩⟩
  rw [h]
  unfold q w
  ring

private theorem odd_four {n g : ℤ} (hn : Odd n) (hg : Odd g) :
    ∃ m : ℤ, Odd m ∧ n-(-3*n*g^2)^3 = 4*m := by
  obtain ⟨a,ha⟩ := odd_square (hn.mul (show Odd (g^3) from hg.pow))
  refine ⟨n*(7+54*a), hn.mul ⟨3+27*a,by ring⟩, ?_⟩
  linear_combination 27*n*ha

/-- The unchanged valuation at 2. -/
theorem unchanged (n b : ℤ) :
    ∃ G z h : ℤ, Input n (1008*b) G z ∧ 21 ∣ z ∧
      n-z^3 = n*h ∧ Odd h := by
  let u := b*q (S n (1008*b))
  refine ⟨2*(14*u),-3*n*(14*u)^2,1+27*n^2*(14*u)^6,
    ⟨?_,by ring⟩, ⟨-28*n*u^2,by ring⟩, by ring,
    ⟨27*n^2*7*(14^5*u^6),by ring⟩⟩
  unfold u
  ring

/-- A fixed valuation two in place of zero. -/
theorem odd_to_four {n b : ℤ} (hn : Odd n) (hb : Odd b) :
    ∃ G z h : ℤ, Input n (63*b) G z ∧ 21 ∣ z ∧
      n-z^3 = 4*h ∧ Odd h := by
  have h63 : Odd (63:ℤ) := ⟨31,by norm_num⟩
  have h7 : Odd (7:ℤ) := ⟨3,by norm_num⟩
  obtain ⟨k,hk,hko⟩ := odd_branch hn (h63.mul hb)
  let g := 7*b*k
  obtain ⟨m,hm,he⟩ := odd_four hn ((h7.mul hb).mul hko)
  refine ⟨2*g,-3*n*g^2,m, ⟨?_,by ring⟩, ⟨-7*n*(b*k)^2,?_⟩, he,hm⟩
  · rw [hk]
    unfold g
    ring
  · unfold g
    ring

/-- A fixed valuation zero in place of two. -/
theorem four_to_odd {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    ∃ G z : ℤ, Input (4*a) (252*b) G z ∧ 21 ∣ z ∧
      Odd (4*a-z^3) := by
  let s := S (4*a) (252*b)
  have hq : Odd (q s) := by
    obtain ⟨w,hw⟩ : Even s :=
      ⟨-27*8*a^2*(252*b)^6, by unfold s S; ring⟩
    rw [hw]
    exact ⟨14*w^2-26*w+45, by unfold q; ring⟩
  have hG : Odd (7*b*q s) := ((show Odd (7:ℤ) from ⟨3,by norm_num⟩).mul hb).mul hq
  let G := 7*b*q s
  refine ⟨G,-3*a*G^2,⟨?_,by ring⟩, ⟨-7*a*(b*q s)^2,?_⟩, ?_⟩
  · unfold G s
    ring
  · unfold G
    ring
  · have hz : Odd ((-3*a*G^2)^3) :=
      (((show Odd (-3:ℤ) from ⟨-2,by norm_num⟩).mul ha).mul (show Odd (G^2) from hG.pow)).pow
    obtain ⟨w,hw⟩ := hz
    exact ⟨2*a-w-1,by omega⟩

#print axioms unchanged
#print axioms odd_to_four
#print axioms four_to_odd

theorem odd_to_four_8 {n b : ℤ} (hn : Odd n) (hb : Odd b) :
    ∃ G z h : ℤ, Input n (504*b) G z ∧ 21 ∣ z ∧
      n-z^3 = 4*h ∧ Odd h := by
  let s := S n (504*b)
  have hq : Odd (q s) := by
    obtain ⟨w,hw⟩ : Even s := by
      refine ⟨-27*n^2*252*(504^5*b^6),?_⟩
      unfold s S
      ring
    rw [hw]
    exact ⟨14*w^2-26*w+45,by unfold q; ring⟩
  have h7 : Odd (7:ℤ) := ⟨3,by norm_num⟩
  let g := 7*b*q s
  obtain ⟨m,hm,he⟩ := odd_four hn ((h7.mul hb).mul hq)
  refine ⟨2*g,-3*n*g^2,m, ⟨?_,by ring⟩, ⟨-7*n*(b*q s)^2,?_⟩, he,hm⟩
  · unfold g s
    ring
  · unfold g
    ring

#print axioms odd_to_four_8

end ThreeCubesResearch.IX.Rank

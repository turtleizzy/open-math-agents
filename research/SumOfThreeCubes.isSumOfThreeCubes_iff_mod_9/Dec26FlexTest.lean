import Dec26FlexSquare

/-! An integral flex criterion equivalent to the three-cubes conjecture. -/
namespace ThreeCubesResearch.Flex
open SumOfThreeCubes

def Test (n s : ℤ) : Prop :=
  ∃ l a v : ℤ, 0<v ∧ Odd v ∧ IsCoprime v s ∧
    IsCoprime v (3*coeff n s l (inv l s a)) ∧
    2*s∣l-v-s*(a+s) ∧ quartic (inv l s a) (coeff n s l (inv l s a)) v=0

theorem forward {n s x y z : ℤ} (hs : s=x+y) (e : n=x^3+y^3+z^3) : Test n s := by
  refine ⟨1+s*z,z^2-(x-y),1,by decide,odd_one,isCoprime_one_left,isCoprime_one_left,?_,?_⟩
  · obtain ⟨k,hk⟩ := Int.even_mul_pred_self z
    refine ⟨-k-y,?_⟩
    rw [hs]
    linear_combination -(x+y)*hk
  · simpa only [one_pow,one_mul] using from_triple hs e 1

private theorem reconstruct {n s z d : ℤ}
    (hp : Even (s+d)) (he : 4*(n-z^3)-s^3=3*s*d^2) :
    ∃ x y : ℤ, x+y=s ∧ n=x^3+y^3+z^3 := by
  obtain ⟨x,hx⟩ := hp
  refine ⟨x,s-x,by ring,?_⟩
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination he + 3*s*(d+2*x-s)*hx

theorem backward {n s : ℤ} (hs : s≠0) (h : Test n s) :
    ∃ x y z : ℤ, x+y=s ∧ n=x^3+y^3+z^3 := by
  obtain ⟨l,a,v,hv,ho,hc,hj,⟨w,hw⟩,he⟩ := h
  obtain ⟨q,b,rfl,hb,_⟩ := (root_iff_line hv hj).mp he
  let z := a+s+2*w
  have hl : l-q^2=s*z := by unfold z; linear_combination hw
  have hd : q∣s^2*(z^2-a) := by
    refine ⟨b-2*q*l,?_⟩
    unfold inv at hb
    linear_combination hb - (l-q^2+s*z)*hl
  rw [sq] at hc
  obtain ⟨d,ed⟩ := hc.of_mul_left_left.pow_right.dvd_of_dvd_mul_left hd
  have hp : Even (s+d) := by
    obtain ⟨t,ht⟩ := (Int.odd_pow.mp ho).resolve_right (by decide)
    obtain ⟨k,hk⟩ := Int.even_mul_pred_self z
    refine ⟨(t+1)*d-k-w,?_⟩
    have ez : z=a+s+2*w := rfl
    linear_combination ed-hk-ez+d*ht
  have eq : 4*(n-z^3)-s^3=3*s*d^2 := by
    have hz : l-s*z=q^2 := by linear_combination hl
    rw [← hz,chart,hz,ed] at he
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hs) hv.ne')
    linear_combination he
  obtain ⟨x,y,hsum,e⟩ := reconstruct hp eq
  exact ⟨x,y,z,hsum,e⟩

theorem at_sum {s : ℤ} (n : ℤ) (hs : s≠0) :
    Test n s ↔ ∃ x y z : ℤ, x+y=s ∧ n=x^3+y^3+z^3 := by
  refine ⟨backward hs,?_⟩
  rintro ⟨x,y,z,e,f⟩
  exact forward e.symm f

theorem pointwise {n : ℤ} (hn : ¬∃ u : ℤ, u^3=n) :
    IsSumOfThreeCubes n ↔ ∃ s : ℤ, s≠0 ∧ Test n s := by
  constructor
  · rintro ⟨x,y,z,e⟩
    refine ⟨x+y,fun h => hn ⟨z,?_⟩,forward rfl e⟩
    linear_combination -e-(x^2-x*y+y^2)*h
  · rintro ⟨s,hs,h⟩
    obtain ⟨x,y,z,_,e⟩ := backward hs h
    exact ⟨x,y,z,e⟩

theorem criterion :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → (¬∃ a : ℤ, a^3=n) →
      ∃ s : ℤ, s≠0 ∧ Test n s := by
  constructor
  · exact fun h n ha hn => (pointwise hn).mp ((h n).mpr ha)
  · intro h n
    refine ⟨mod_9_of_isSumOfThreeCubes n,fun ha => ?_⟩
    by_cases hc : ∃ a : ℤ, a^3=n
    · obtain ⟨a,rfl⟩ := hc
      exact ⟨a,0,0,by ring⟩
    exact (pointwise hc).mpr (h n ha hc)

#print axioms forward
#print axioms backward
#print axioms at_sum
#print axioms pointwise
#print axioms criterion

end ThreeCubesResearch.Flex

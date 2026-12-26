import Dec26TriPowers

/-! All signed levels. The pair sum is imposed modulo every requested
power of three, and the norm equation holds over the integers. -/
namespace ThreeCubesResearch.TriLift
open NormLift SumOfThreeCubes

def Progressions (n : ℤ) : Prop :=
  ∃ p s : ℤ, 1 < p ∧ (n ≠ 0 → IsCoprime (24*n) p) ∧ (s=1 ∨ s= -1) ∧
    ∀ j k : ℕ, ∃ x y z : ℤ, z^3+s*p^j*(x^2-x*y+y^2)=n ∧ 3^k ∣ x+y-s*p^j

theorem signed (n : ℤ) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    Progressions n := by
  by_cases hz : n=0
  · subst n
    refine ⟨2,1,by decide,fun h => (h rfl).elim,Or.inl rfl,fun j k => ?_⟩
    exact ⟨2^j,0,-(2^j),by ring,by simp⟩
  have h4 : n%9≠4 := fun e => ha (Or.inl (show n ≡ 4 [ZMOD 9] from e))
  have h5 : n%9≠5 := fun e => ha (Or.inr (show n ≡ 5 [ZMOD 9] from e))
  have either : Allowed n ∨ Allowed (-n) := by unfold Allowed; omega
  rcases either with h|h
  · obtain ⟨p,hp,cp,hh⟩ := progression hz h
    refine ⟨p,1,hp,fun _ => cp,Or.inl rfl,fun j k => ?_⟩
    simpa only [one_mul,Output,form] using hh j k
  · obtain ⟨p,hp,cp,hh⟩ := progression (neg_ne_zero.mpr hz) h
    rw [mul_neg] at cp
    refine ⟨p,-1,hp,fun _ => by simpa only [neg_neg] using cp.neg_left,Or.inr rfl,fun j k => ?_⟩
    obtain ⟨x,y,z,eq,ht⟩ := hh j k
    refine ⟨-x,-y,-z,?_,?_⟩
    · unfold form at eq
      linear_combination -eq
    · rw [show -x+ -y- -1*p^j= -(x+y-p^j) by ring]
      exact dvd_neg.mpr ht

theorem at_nine {n p x y z : ℤ} (he : z^3+p*(x^2-x*y+y^2)=n)
    (hs : 9 ∣ x+y-p) : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  have hn : n ≡ x^3+y^3+z^3 [ZMOD 9] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show x^3+y^3+z^3-n=(x+y-p)*(x^2-x*y+y^2) by linear_combination he]
    exact dvd_mul_of_dvd_left hs _
  have h := mod_9_of_isSumOfThreeCubes (x^3+y^3+z^3) ⟨x,y,z,rfl⟩
  exact fun e => h (e.imp hn.symm.trans hn.symm.trans)

theorem progressions_iff (n : ℤ) :
    Progressions n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  refine ⟨?_,signed n⟩
  rintro ⟨_,_,_,_,_,h⟩
  obtain ⟨x,y,z,he,hs⟩ := h 0 2
  exact at_nine he hs

#print axioms signed
#print axioms progressions_iff
end ThreeCubesResearch.TriLift

import CoprimeTangentTransfer

/-! # The common prime factors of a tangent output

At a prime where the three numerators, the denominator, the level, and 3
are units, a primitive direction can make all four output coordinates
vanish precisely when the sum of one pair of numerator cubes vanishes.
-/
namespace ThreeCubesResearch.QuarticTangentBasePrimes

open CubicPath CoprimeTangentTransfer

section Ring
variable {R : Type*} [CommRing R]

theorem resultant {n a b c d : R} (h : a^3+b^3+c^3=n*d^3) :
    (a*b)^3*(n*(c^3+n*d^3))^2+(n*d*c)^3*(b^3-a^3)^2 =
      n^2*(a^3+b^3)^2*(a^3+c^3)*(b^3+c^3) := by
  calc _ = n^2*((a*b)^3*(c^3+n*d^3)^2+(n*d^3)*c^3*(b^3-a^3)^2) := by ring
       _ = _ := by rw [← h]; ring

private theorem binary_identity (j k l m s t : R) :
    t^6*(l^3*k^2+m^3*j^2) =
      l^3*(j*s^3+k*t^3)*(j*s^3+k*t^3-2*j*s^3) +
      j^2*(l*s^2+m*t^2)*((l*s^2)^2-l*s^2*(m*t^2)+(m*t^2)^2) := by ring

theorem pencil_resultant {n a b c d s t : R} (h : a^3+b^3+c^3=n*d^3)
    (hs : sigma n a b c d s t = 0) (ht : tau n a b c d s t = 0) :
    t^6*(n^2*(a^3+b^3)^2*(a^3+c^3)*(b^3+c^3)) = 0 := by
  rw [← resultant h]
  have cert := binary_identity (b^3-a^3) (n*(c^3+n*d^3)) (a*b) (n*d*c) s t
  unfold sigma at hs
  unfold tau at ht
  simpa only [hs,ht,mul_zero,zero_mul,add_zero] using cert

private theorem vanish {n a b c d s t : R} (hs : sigma n a b c d s t = 0)
    (ht : tau n a b c d s t = 0) (i : Fin 4) : move n a b c d s t i = 0 := by
  simp [move,hs,ht]

private theorem third_pair {n a b c d : R} (h : a^3+b^3+c^3=n*d^3) (e : a^3+b^3=0) :
    ∀ i, move n a b c d (a*c^2) (b^2*d) i = 0 := by
  have eb : b^3 = -a^3 := by linear_combination e
  apply vanish
  · calc _ = (b^3-a^3)*a^3*(c^3)^2 + (n*d^3)*(c^3+n*d^3)*(b^3)^2 := by unfold sigma; ring
         _ = 0 := by rw [← h,e,zero_add,eb]; ring
  · calc _ = b*c*(a^3*c^3+(n*d^3)*b^3) := by unfold tau; ring
         _ = 0 := by rw [← h,e,zero_add,eb]; ring

private theorem first_pair {n a b c d : R} (h : a^3+b^3+c^3=n*d^3) (e : a^3+c^3=0) :
    ∀ i, move n a b c d (a*b) (c*d) i = 0 := by
  have ec : c^3 = -a^3 := by linear_combination e
  apply vanish
  · calc _ = (b^3-a^3)*a^3*b^3 + (n*d^3)*(c^3+n*d^3)*c^3 := by unfold sigma; ring
         _ = 0 := by rw [← h,ec]; ring
  · calc _ = a^3*b^3+(n*d^3)*c^3 := by unfold tau; ring
         _ = 0 := by rw [← h,ec]; ring

private theorem second_pair {n a b c d : R} (h : a^3+b^3+c^3=n*d^3) (e : b^3+c^3=0) :
    ∀ i, move n a b c d (a*b) (-(c*d)) i = 0 := by
  have ec : c^3 = -b^3 := by linear_combination e
  apply vanish
  · calc _ = (b^3-a^3)*a^3*b^3 - (n*d^3)*(c^3+n*d^3)*c^3 := by unfold sigma; ring
         _ = 0 := by rw [← h,ec]; ring
  · calc _ = a^3*b^3+(n*d^3)*c^3 := by unfold tau; ring
         _ = 0 := by rw [← h,ec]; ring

end Ring

section Field
variable {K : Type*} [Field K]

theorem common_zero_iff {n a b c d : K} (h : a^3+b^3+c^3=n*d^3)
    (h3 : (3:K) ≠ 0) (hn : n ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (∃ s t : K, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ i, move n a b c d s t i = 0) ↔
      a^3+b^3=0 ∨ a^3+c^3=0 ∨ b^3+c^3=0 := by
  constructor
  · rintro ⟨s,t,st,allzero⟩
    by_cases ab : a^3+b^3=0
    · exact Or.inl ab
    right
    have hτ : tau n a b c d s t = 0 := by
      rcases st with hs | ht
      · have rel : b*move n a b c d s t 0-a*move n a b c d s t 1 =
            -(3*s*(a^3+b^3))*tau n a b c d s t := by simp [move,direction]; ring
        rw [allzero,allzero,mul_zero,mul_zero,sub_zero] at rel
        exact (mul_eq_zero.mp rel.symm).resolve_left (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h3 hs) ab))
      · have rel : d*move n a b c d s t 2-c*move n a b c d s t 3 =
            -(3*t*(a^3+b^3))*tau n a b c d s t := by
          simp [move,direction]; linear_combination (3*t*tau n a b c d s t)*h
        rw [allzero,allzero,mul_zero,mul_zero,sub_zero] at rel
        exact (mul_eq_zero.mp rel.symm).resolve_left (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h3 ht) ab))
    have hσ : sigma n a b c d s t = 0 := by
      have rel : sigma n a b c d s t * a = 0 := by simpa [move,hτ] using allzero 0
      exact (mul_eq_zero.mp rel).resolve_right ha
    have ht : t ≠ 0 := by
      intro e
      have hs := st.resolve_right (not_not_intro e)
      exact (mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero 2 hs)) (by simpa [tau,e] using hτ)
    have z := (mul_eq_zero.mp (pencil_resultant h hσ hτ)).resolve_left (pow_ne_zero 6 ht)
    rcases mul_eq_zero.mp z with z | bc
    · exact Or.inl ((mul_eq_zero.mp z).resolve_left (mul_ne_zero (pow_ne_zero 2 hn) (pow_ne_zero 2 ab)))
    · exact Or.inr bc
  · rintro (ab | ac | bc)
    · exact ⟨a*c^2,b^2*d,Or.inl (mul_ne_zero ha (pow_ne_zero 2 hc)),third_pair h ab⟩
    · exact ⟨a*b,c*d,Or.inl (mul_ne_zero ha hb),first_pair h ac⟩
    · exact ⟨a*b,-(c*d),Or.inl (mul_ne_zero ha hb),second_pair h bc⟩

end Field

#print axioms resultant
#print axioms common_zero_iff
end ThreeCubesResearch.QuarticTangentBasePrimes

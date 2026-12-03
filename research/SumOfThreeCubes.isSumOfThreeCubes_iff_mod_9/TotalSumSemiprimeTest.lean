import TotalSumDenseMask

/-! The unique square of the required parity and the diagonal/off-diagonal
decomposition in the quadratic-character test. -/
namespace ThreeCubesResearch.TotalSumSemiprimeTest

theorem unique_parity_integer (q : ℝ) (d : ℤ) :
    ∃! m : ℤ, (2:ℤ) ∣ m-d ∧ q-1≤(m:ℝ) ∧ (m:ℝ)<q+1 := by
  let a := (q-1-(d:ℝ))/2
  let k : ℤ := ⌈a⌉
  have hk : a≤(k:ℝ) := Int.le_ceil _
  have hk' : (k:ℝ)<a+1 := Int.ceil_lt_add_one _
  refine ⟨d+2*k, ⟨⟨k,by ring⟩,?_,?_⟩, ?_⟩
  · push_cast; dsimp [a] at hk; linarith
  · push_cast; dsimp [a] at hk'; linarith
  · intro l hl
    obtain ⟨⟨s,hs⟩,hl1,hl2⟩ := hl
    have he : (l:ℝ)-(d:ℝ)=2*(s:ℝ) := by exact_mod_cast hs
    have ha : (s:ℝ)<(k:ℝ)+1 := by dsimp [a] at hk; linarith
    have hb : (k:ℝ)<(s:ℝ)+1 := by dsimp [a] at hk'; linarith
    have hai : s<k+1 := by exact_mod_cast ha
    have hbi : k<s+1 := by exact_mod_cast hb
    omega

theorem exact_transfer (d x n m : ℤ) (parity : (2:ℤ) ∣ m-d) :
    3*d*m^2=4*(n-x^3)-d^3 ↔
      ∃ y : ℤ, 2*y-d=m ∧ x^3+y^3+(d-y)^3=n := by
  obtain ⟨k,hk⟩ := parity
  have hmk : m=d+2*k := by omega
  constructor
  · intro hs
    rw [hmk] at hs
    exact ⟨d+k,by omega,by nlinarith [hs]⟩
  · rintro ⟨y,he,h⟩
    rw [← he,← h]
    ring

theorem square_expansion {I : Type*} [DecidableEq I] (S : Finset I) (a : I → ℝ) :
    (∑ i∈S,a i)^2 = ∑ i∈S,(a i)^2 + ∑ i∈S,∑ j∈S.erase i,a i*a j := by
  rw [pow_two,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  have h := Finset.sum_erase_add S (fun j => a i*a j) hi
  nlinarith

end ThreeCubesResearch.TotalSumSemiprimeTest
#print axioms ThreeCubesResearch.TotalSumSemiprimeTest.unique_parity_integer
#print axioms ThreeCubesResearch.TotalSumSemiprimeTest.exact_transfer
#print axioms ThreeCubesResearch.TotalSumSemiprimeTest.square_expansion

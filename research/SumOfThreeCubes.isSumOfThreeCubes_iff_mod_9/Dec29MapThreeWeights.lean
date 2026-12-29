import Dec29MapThreeModel

/-! Valuation weights after the linear change to the model at three. -/
namespace ThreeCubesResearch.MapThree

/-- Twelve times the valuation of the coefficient of the initial
term in a transformed monomial. The shifts o = 0,1,2 are for the
ordinary total, the difference and the first pair sum respectively. -/
def weight (a b i r k o n : ℤ) : ℤ :=
  12*n+4*(a*(i+r)-b)-6*i-3*r+4*k+3*o

theorem separate {a b i r o n m k l : ℤ}
    (hk : 0≤k ∧ k≤2) (hl : 0≤l ∧ l≤2)
    (h : weight a b i r k o n = weight a b i r l o m) : k=l := by
  unfold weight at h
  omega

theorem match_shift {a b i r n m k l : ℤ}
    (h : weight a b i r k 2 n=0)
    (h' : weight a b i r l 0 m= -2) : 3 ∣ l-k-1 := by
  unfold weight at *
  omega

theorem first_order {K : Type*} [Field K] [CharP K 3]
    {a b i r n m k l : ℤ} (v : K)
    (h : weight a b i r k 2 n=0)
    (h' : weight a b i r l 0 m= -2) :
    l*v-k*v=v := by
  have e : ((l-k-1:ℤ):K)=0 :=
    (CharP.intCast_eq_zero_iff K 3 _).mpr (match_shift h h')
  push_cast at e
  linear_combination v*e

theorem zero_V {a b n : ℤ} : weight a b 0 0 0 1 n ≠ 0 := by
  unfold weight
  simp
  omega

theorem unit_V {a b n : ℤ} (ha : 0≤a ∧ a≤2) (hb : 0≤b ∧ b≤2)
    (h : weight a b 0 1 0 1 n=0) : a=b := by
  unfold weight at h
  simp at h
  omega

theorem zero_B (a n : ℤ) :
    0 < weight a 2 0 0 0 0 n ∨ weight a 2 0 0 0 0 n < -2 := by
  unfold weight
  simp
  omega

theorem zero_DU (a n : ℤ) :
    weight a 2 0 0 0 2 n ≠ 2 := by
  unfold weight
  simp
  omega

#print axioms separate
#print axioms match_shift
#print axioms first_order
#print axioms zero_V
#print axioms unit_V
#print axioms zero_B
#print axioms zero_DU

end ThreeCubesResearch.MapThree

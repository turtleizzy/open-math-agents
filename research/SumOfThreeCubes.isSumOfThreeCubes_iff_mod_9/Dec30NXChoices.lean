import Dec30NXPell

/-! The fixed pair sum and scale meet both congruences at every parameter. -/

namespace ThreeCubesResearch.NX
open MarkedShift

set_option maxHeartbeats 2000000

namespace FixedPair

structure Choice (n d l : ℤ) : Prop where
  dval : d=1 ∨ d=3
  lval : l=1 ∨ l=2
  div : ∀ s, 6*d ∣ offset n d l s

variable {n d l s w j σ : ℤ}

theorem choices (h : n%3=2 ∨ 9∣n) : ∃ d l, Choice n d l := by
  rcases h with g|g
  · by_cases e : 2∣n
    · refine ⟨1,2,Or.inl rfl,Or.inr rfl,fun s => ?_⟩
      unfold offset
      norm_num
      omega
    refine ⟨1,1,Or.inl rfl,Or.inl rfl,fun s => ?_⟩
    unfold offset
    norm_num
    omega
  by_cases e : 2∣n
  · refine ⟨3,2,Or.inr rfl,Or.inr rfl,fun s => ?_⟩
    unfold offset
    norm_num
    omega
  refine ⟨3,1,Or.inr rfl,Or.inl rfl,fun s => ?_⟩
  unfold offset
  norm_num
  omega

theorem Choice.linear (h : Choice n d l) (hs : σ^2=1)
    (sz : 1000<σ*s) (ns : |n|<σ*s) (e : offset n d l s=6*d*j) :
    σ*s ≤ -σ*j ∧ -σ*j ≤ 210000*(σ*s) := by
  have sign : σ=1 ∨ σ= -1 := by
    have f : (σ-1)*(σ+1)=0 := by linear_combination hs
    rcases mul_eq_zero.mp f with t|t <;> omega
  unfold offset at e
  rcases h.dval with rfl|rfl <;> rcases h.lval with rfl|rfl <;>
    rcases sign with rfl|rfl <;> norm_num at e sz ns ⊢ <;> constructor <;> linarith only [e,sz,(abs_lt.mp ns).1,(abs_lt.mp ns).2]

theorem Choice.growth (h : Choice n d l) (hs : σ^2=1)
    (sz : 1000<σ*s) (hw : 0<w) (p : s^2+1=2*w^2) :
    (σ*s)^3 ≤ H d l s w := by
  have su : (σ*s)^2=s^2 := by rw [mul_pow,hs,one_mul]
  have su' : s≤σ*s := by nlinarith
  have gw : σ*s ≤ 2*w := by nlinarith
  have fg : (σ*s)^2 ≤ 2*G s := by unfold G; nlinarith
  have d1 : 1≤d := by rcases h.dval with h|h <;> omega
  have l1 : 1≤l := by rcases h.lval with h|h <;> omega
  have dc : 4 ≤ 6*d*l^3 :=
    le_trans (by norm_num : (4:ℤ)≤6*1*1) <|
      mul_le_mul (by omega) (one_le_pow₀ l1) (by norm_num) (by omega)
  have g0 : 0<G s := by nlinarith
  have hi := mul_le_mul gw fg (sq_nonneg _) (by positivity)
  unfold H
  nlinarith only [hi,mul_le_mul_of_nonneg_right dc (show 0≤w*G s by positivity)]

#print axioms choices
#print axioms Choice.linear
#print axioms Choice.growth

end FixedPair

end ThreeCubesResearch.NX

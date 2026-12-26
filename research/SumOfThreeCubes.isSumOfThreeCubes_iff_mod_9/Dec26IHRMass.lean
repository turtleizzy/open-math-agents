import Dec26Image63Mass

/-! Joint images of two order-four local quotients. -/
namespace ThreeCubesResearch.LocalHalf
open Finset

theorem mass_four_sharp {m a b : ℤ} (odd : m=2 ∨ 8≤m)
    (left : m≤4*a) (right : m≤4*b) :
    16 + m - 6*(a+b) ≤ 6*Good m a b := by
  unfold Good
  split <;> omega

theorem aggregate_four_sharp {ι : Type*} (s : Finset ι) (m a b : ι → ℤ)
    (hyp : ∀ i∈s, (m i=2 ∨ 8≤m i) ∧ m i≤4*a i ∧ m i≤4*b i) :
    16*(s.card:ℤ) + (∑ i ∈ s, m i) - 6*((∑ i ∈ s, a i)+(∑ i ∈ s, b i)) ≤
      6*∑ i ∈ s, Good (m i) (a i) (b i) := by
  have h := sum_le_sum (s:=s) (fun i hi => mass_four_sharp (hyp i hi).1 (hyp i hi).2.1
    (hyp i hi).2.2)
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at h
  linarith

end ThreeCubesResearch.LocalHalf

namespace ThreeCubesResearch.HeightReview

/-- A three-bit mask denotes a coordinate subspace of 𝔽₂³. -/
def size (mask : ℕ) : ℕ :=
  2 ^ (mask % 2 + mask / 2 % 2 + mask / 4 % 2)

/-- A weighted sum on the source and the three kernel masks. -/
def mix (f : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  5*f 1 1 0 0 + 9*f 1 0 1 0 + 2*f 1 1 1 0 + 21*f 1 0 0 1 + 3*f 1 1 1 1 +
  f 7 7 4 3 + 6*f 7 1 2 3 + f 7 4 3 3

theorem three_moments :
    mix (fun _ _ _ _ => 1)=48 ∧
    mix (fun m _ _ _ => size m)=144 ∧
    mix (fun _ a _ _ => size a)=72 ∧
    mix (fun _ _ b _ => size b)=72 ∧
    mix (fun _ _ _ c => size c)=96 ∧
    mix (fun _ a b _ => size (a &&& b))=54 ∧
    mix (fun _ a _ c => size (a &&& c))=60 ∧
    mix (fun _ _ b c => size (b &&& c))=60 ∧
    mix (fun _ a b c => size (a &&& b &&& c))=51 ∧
    mix (fun m a b c => if size m=2 ∧ size a=1 ∧ size b=1 ∧ size c=1 then 1 else 0)=0 := by
  decide

end ThreeCubesResearch.HeightReview

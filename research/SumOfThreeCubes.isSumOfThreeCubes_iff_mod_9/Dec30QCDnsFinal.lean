import Dec30QCDnsDense
import Dec30QCDnsPadic
import Dec30QCDnsIrred

/-! A dense set of minimal-index rational planes has no local obstruction to the target. -/
namespace ThreeCubesResearch.QC

namespace Dns

open CubicPath PrimeDenominatorForms CubicValueCRT Spl

variable {n i j h k u v w a b c d s t : ℤ} {p M : ℕ}

variable {lo hi : ℝ}

theorem choose_slope (nz : n ≠ 0) (hp : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hm : M ≠ 0) (hn : IsCoprime (M:ℤ) (630*n)) (hk : IsCoprime (M:ℤ) k)
    (e : lo < hi) (L : ℕ) :
    ∃ i j : ℤ, (L:ℤ) < j ∧ 1 < j ∧ (i:ℝ)/j ∈ Set.Ioo lo hi ∧
      i ≡ k [ZMOD (M:ℤ)] ∧ j ≡ 1 [ZMOD (M:ℤ)] ∧ (Chosen n i j ∨ Chosen (-n) i j) := by
  rcases Sft.choose_sign hp with a|a
  · obtain ⟨i,j,r,p,t,u,v,c⟩ := dense nz a hm hn hk e L
    exact ⟨i,j,r,p,t,u,v,Or.inl c⟩
  have h : IsCoprime (M:ℤ) (630*(-n)) := by rw [mul_neg]; exact hn.neg_right
  obtain ⟨i,j,r,p,t,u,v,c⟩ := dense (neg_ne_zero.mpr nz) a hm h hk e L
  exact ⟨i,j,r,p,t,u,v,Or.inr c⟩

theorem everywhere (nz : n ≠ 0) (hp : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (M : ℕ) (hm : M ≠ 0) (hn : IsCoprime (M:ℤ) (630*n)) (k : ℤ)
    (hk : IsCoprime (M:ℤ) k) (lo hi : ℝ) (e : lo < hi) (L : ℕ) :
    ∃ i j h : ℤ, (L:ℤ) < j ∧ 1 < j ∧ IsCoprime i j ∧ (i:ℝ)/j ∈ Set.Ioo lo hi ∧
      i ≡ k [ZMOD (M:ℤ)] ∧ j ≡ 1 [ZMOD (M:ℤ)] ∧ (∃ w : ℤ, j=(1+n^2*w^3)^3) ∧
      j ∣ i*h+3 ∧ Irred i j h ∧
      Row.Full (Row.first i j h) (Row.second i j) 2 ∧
      (Row.first i j h).S*(Row.second i j).x-(Row.second i j).S*(Row.first i j h).x=j^2 ∧
      Local i j h n ∧ ∀ (p : ℕ) [Fact p.Prime],
        ∃ s t : ℤ_[p], F (i:ℤ_[p]) j h s t=(n:ℤ_[p]) := by
  obtain ⟨i,j,r,a,t,u,v,c⟩ := choose_slope nz hp hm hn hk e L
  have co : IsCoprime i j := c.elim Chosen.cop Chosen.cop
  obtain ⟨h,m⟩ := Row.inverse co
  have d : ∃ w : ℤ, j=(1+n^2*w^3)^3 := by
    rcases c with c|c
    · exact c.den
    simpa only [neg_sq] using c.den
  have local₀ : Local i j h n := by
    rcases c with c|c
    · exact c.all m
    exact (c.all m).negate
  exact ⟨i,j,h,r,a,co,t,u,v,d,m,irred co a h,(Row.sharp (by omega) co m).2.1,
    Row.determinant ..,local₀,local₀.padic⟩

#print axioms choose_slope
#print axioms everywhere
#print axioms Row.basis
#print axioms in_plane

end Dns

end ThreeCubesResearch.QC

import Dec30IXConeSparse

/-! Rigidity in the endpoint coefficient estimate at the minimal degrees. -/
namespace ThreeCubesResearch.IX.DropTight

open Polynomial

theorem endpoints {l m i i₀ j j₀ ω ω' K K' : ℤ}
    (hl : 2*i+ω ≤ l) (hm : 2*j+ω' ≤ m)
    (hS : l-ω-i-j-1 ≤ K) (hT : m-ω'-i-j-1 ≤ K')
    (hk : K ≤ -1) (hk' : K' ≤ -1) :
    i=j ∧ l=2*i+ω ∧ m=2*j+ω' ∧ K= -1 ∧ K'= -1 ∧
    l=i₀+(i+ω-i₀)+j ∧ m=j₀+(j+ω'-j₀)+i := by omega

/-- In the equality case of the weighted coefficient argument,
both projected contents must be affine over the full test intervals. -/
theorem tight {K : Type*} [Field K] [CharZero K]
    {P : K[X]} {t : K} {m a i o j g : ℕ}
    {w x ξ r M A D : ℝ}
    (ht : t ≠ 0) (hp : P ≠ 0) (hf : (X-C t)^m ∣ P)
    (ha : a=m+i+o) (hd : P.natDegree+i=a+g)
    (hw : 0 < w) (hx : x ≤ i*w) (hD : D ≤ j*w)
    (hl : ((i:ℝ)+o+j-1/2)*w ≤ M-A-D)
    (hr : r < A) (hg : r+g*w ≤ ξ)
    (hc : ξ-r-x-D ≤ -w)
    (hu : ((o:ℝ)+g)*w ≤ a*w-x+ξ-D-A)
    (hz : ∀ n : ℕ, a*w-x+ξ-M < n*w → n*w ≤ a*w-x+ξ-D-A → P.coeff n = 0) :
    x=i*w ∧ D=j*w ∧ ξ=r+g*w ∧ i+j=g+1 := by
  have he : (P.natDegree:ℝ)+i=a+g := by exact_mod_cast hd
  have ht' := congrArg (fun z : ℝ => z*w) he
  have hlo : a*w-x+ξ-M < (P.natDegree:ℝ)*w := by
    have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) g) hw.le
    have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) o) hw.le
    have h₃ := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hw.le
    linarith
  have hu' : ((o+g:ℕ):ℝ)*w ≤ a*w-x+ξ-D-A := by simpa using hu
  have he' : P.natDegree=m+(o+g) := by omega
  have hgap := Cone.weighted_gap ht hp hf he' hw hlo hu' hz
  rw [Nat.cast_add] at hgap
  have h₁ : i+j ≤ g+1 := by
    by_contra! h
    have h' : (g:ℝ)+2 ≤ i+j := by
      exact_mod_cast (show g+2 ≤ i+j by omega)
    have h'' := mul_le_mul_of_nonneg_right h' hw.le
    linarith
  have h₂ : g+1 ≤ i+j := by
    have h' : (g:ℝ)+1 ≤ i+j := by
      apply (mul_le_mul_iff_left₀ hw).mp
      linarith
    exact_mod_cast h'
  have heq : (i:ℝ)+j=g+1 := by exact_mod_cast h₁.antisymm h₂
  have h₃ := congrArg (fun z : ℝ => z*w) heq
  exact ⟨by linarith, by linarith, by linarith, h₁.antisymm h₂⟩

theorem interior {w v D t y s : ℝ}
    (hy : y<w) (hs : s<v)
    (ht : -y ≤ t) (ht' : t ≤ 2*D+s) :
    w < 2*w+t ∧ 2*w+t < 2*w+2*D+v ∧
    v < 2*v+2*D-t ∧ 2*v+2*D-t < 2*v+2*D+w := by
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

/-- At the cusp the left residual times the right denominator has
X-index a. The other product can only have indices a−1 and a−1+i.
These sets are disjoint when i≥2. Neither contains e. -/
theorem disjoint {a e i : ℕ} (hi : 2 ≤ i) (hi' : 2*i+e ≤ a) :
    a ≠ a-1 ∧ a ≠ a-1+i ∧ e ≠ a ∧ e ≠ a-1 ∧ e ≠ a-1+i := by omega

#print axioms endpoints
#print axioms tight
#print axioms interior
#print axioms disjoint


theorem cusp {K : Type*} [Field K] {P Q : K[X]} {a e i : ℕ}
    (hi : 2 ≤ i) (hi' : 2*i+e ≤ a)
    (hP : ∀ n ≠ a, P.coeff n = 0)
    (hQ : ∀ n, n ≠ a-1 → n ≠ a-1+i → Q.coeff n = 0)
    (hne : P ≠ 0 ∨ Q ≠ 0) :
    P-Q ≠ 0 ∧ (P-Q).coeff e = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := disjoint hi hi'
  refine ⟨?_,by rw [coeff_sub,hP e h₃,hQ e h₄ h₅,sub_zero]⟩
  intro h
  have eq := sub_eq_zero.mp h
  have hzero : P=0 := by
    ext n
    rw [coeff_zero]
    rcases eq_or_ne n a with h|h
    · rw [eq,h,hQ a h₁ h₂]
    exact hP n h
  rcases hne with hne | hne
  · exact hne hzero
  exact hne (eq.symm.trans hzero)

#print axioms cusp

end ThreeCubesResearch.IX.DropTight

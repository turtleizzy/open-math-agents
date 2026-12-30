import Dec30IXConeSparse

/-! Degree comparison at the selected side of a cubic change. -/
namespace ThreeCubesResearch.IX.DropCost

open Polynomial

/-- A form of the weighted gap argument retaining the real lower
bound M-A-D and the actual combined cost x+D. -/
theorem real_gap {K : Type*} [Field K] [CharZero K]
    {P : K[X]} {t : K} {m a i o g : ℕ}
    {w x ξ r M A D k : ℝ}
    (ht : t ≠ 0) (hp : P ≠ 0) (hf : (X-C t)^m ∣ P)
    (ha : a=m+i+o) (hd : P.natDegree+i=a+g)
    (hw : 0 < w)
    (hr : r < A) (hg : r+g*w ≤ ξ)
    (hc : ξ-r-x-D ≤ k*w)
    (hu : ((o:ℝ)+g)*w ≤ a*w-x+ξ-D-A)
    (hz : ∀ n : ℕ, a*w-x+ξ-M < n*w → n*w ≤ a*w-x+ξ-D-A → P.coeff n = 0) :
    M-A-D < (k+1+o)*w+x+D ∨ M-A-D < (k+i)*w := by
  have he : (P.natDegree:ℝ)+i=a+g := by exact_mod_cast hd
  have ht' := congrArg (fun z : ℝ => z*w) he
  by_cases h : (P.natDegree:ℝ)*w ≤ a*w-x+ξ-M
  · have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) g) hw.le
    exact Or.inr (by linarith)
  have hu' : ((o+g:ℕ):ℝ)*w ≤ a*w-x+ξ-D-A := by simpa using hu
  have he' : P.natDegree=m+(o+g) := by omega
  have hgap := Cone.weighted_gap ht hp hf he' hw (not_le.mp h) hu' hz
  rw [Nat.cast_add] at hgap
  exact Or.inl (by linarith)

/-- When a component has one active slope at the midpoint, no
loss for width is needed in the weighted test. -/
theorem one_slope {M A D x k i w : ℝ}
    (hc : x+D ≤ i*w)
    (h : M-A-D < (k+1+0)*w+x+D ∨ M-A-D < (k+i)*w) (hw : 0<w) :
    M-A-D < (k+1+i)*w := by rcases h with h|h <;> linarith

/-- The extra lower bound for the determinant at the left gap.
The contribution p*W is the order paid by the right denominator
on projection from the cusp to the original left law. -/
theorem left_cost {M A D c W D₂ H y e l p w : ℝ}
    (ha : A = (e+l+1/2)*w-c-e*H)
    (hm : 2*l*w+D₂-c-e*y+p*W ≤ M)
    (hd : D ≤ D₂)
    (he : 0 ≤ e) (hh : w+y ≤ H)
    (hp : 0 ≤ p) (hW : 2*w-y ≤ W) :
    (l-1/2+2*p)*w-p*y ≤ M-A-D := by
  have h₁ := mul_le_mul_of_nonneg_left hh he
  have h₂ := mul_le_mul_of_nonneg_left hW hp
  linarith

/-- Extra lower bound from the right gap, with the shift of the
left residual having slope s+1 over an initial length V-v. -/
theorem right_cost {M A D d V D₂ H t e m s v : ℝ}
    (ha : A = (e+m+1/2)*v-d-e*H)
    (hm : 2*m*v+D₂-d-e*t+s*(V-v) ≤ M)
    (hd : D+v ≤ D₂)
    (he : 0 ≤ e) (hh : v+t ≤ H)
    (hs : 0 ≤ s) (hV : 2*v-t ≤ V) :
    (m+1/2+s)*v-s*t ≤ M-A-D := by
  have h₁ := mul_le_mul_of_nonneg_left hh he
  have h₂ := mul_le_mul_of_nonneg_left hV hs
  linarith

theorem left_degree {l e p s k w y : ℝ}
    (hw : 0<w) (hy : 0 ≤ y)
    (hp : p ≤ e-s)
    (hh : (e-s)*y < (l+1/2-2*(s+1))*w)
    (h : (l-1/2+2*p)*w-p*y < (k+1+(s+1))*w) :
    2*p+s-1 < k := by
  apply (mul_lt_mul_iff_left₀ hw).mp
  have h₁ := mul_le_mul_of_nonneg_right hp hy
  linarith

theorem right_degree {m e s k v t : ℝ}
    (hv : 0<v) (ht : 0 ≤ t)
    (hs : s ≤ e-s)
    (hh : (e-s)*t < (m+1/2-2*s)*v)
    (h : (m+1/2+s)*v-s*t < (k+1+s+1)*v) :
    2*s-2 < k := by
  apply (mul_lt_mul_iff_left₀ hv).mp
  have h₁ := mul_le_mul_of_nonneg_right hs ht
  linarith

#print axioms real_gap
#print axioms one_slope
#print axioms left_cost
#print axioms right_cost
#print axioms left_degree
#print axioms right_degree

/-- An index migration before the cusp changes both costs by
opposite amounts. For the left test one needs only the upper
bound on normalized content difference, for the right the lower. -/
theorem migration_left {a b L R line : ℝ} (ha : a ≤ line)
    (hr : R=min 0 b)
    (hp : (a=line ∧ b= -line ∧ L=min 0 a) ∨ (0 ≤ b ∧ L ≤ a)) :
    L-R ≤ line := by
  rcases hp with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂⟩
  · rw [h₃,hr,h₁,h₂]
    rcases le_total 0 line with h|h
    · rw [min_eq_left h, min_eq_right (by linarith)]
      linarith
    rw [min_eq_right h, min_eq_left (by linarith)]
    linarith
  · rw [hr,min_eq_left h₁]
    linarith

theorem migration_right {a b L R line : ℝ} (hb : b ≤ -line)
    (hr : R=min 0 b)
    (hp : (a=line ∧ b= -line ∧ L=min 0 a) ∨ 0 ≤ L) :
    line ≤ L-R := by
  rcases hp with ⟨h₁,h₂,h₃⟩|h
  · rw [h₃,hr,h₁,h₂]
    rcases le_total 0 line with h|h
    · rw [min_eq_left h, min_eq_right (by linarith)]
      linarith
    rw [min_eq_right h, min_eq_left (by linarith)]
    linarith
  · have h₂ := min_le_right (0:ℝ) b
    linarith

theorem transfer {t u s w P Q P₀ Q₀ x D : ℝ}
    (ht : t=u+w) (hx : x=P-P₀) (hD : D=Q₀-Q)
    (h : P-Q ≤ (s+1)*t) (h₀ : (s+1)*u ≤ P₀-Q₀) :
    x+D ≤ (s+1)*w := by
  rw [ht] at h
  linarith

theorem left_bound {e p s k : ℤ} (hle : p ≤ s)
    (hk : (2:ℝ)*p+s-1 < (k:ℝ)-3*e-1) :
    3*e+3*p+1 ≤ k := by
  have h : 2*p+s-1 < k-3*e-1 := by exact_mod_cast hk
  omega

theorem right_bound {e p s k : ℤ} (hle : p ≤ s)
    (hk : (2:ℝ)*s-2 < (k:ℝ)-3*e-1) :
    3*e+2*p ≤ k := by
  have h : 2*s-2 < k-3*e-1 := by exact_mod_cast hk
  omega

theorem small_right {v t k : ℝ}
    (hv : 0 < v)
    (ht : 9*t < (3/2)*v)
    (hi : (5+1/2+2)*v-2*t < (k-3*11-1+1+2+1)*v) :
    37 < k := by
  apply (mul_lt_mul_iff_left₀ hv).mp
  linarith

#print axioms migration_left
#print axioms migration_right
#print axioms transfer
#print axioms left_bound
#print axioms right_bound
#print axioms small_right

end ThreeCubesResearch.IX.DropCost

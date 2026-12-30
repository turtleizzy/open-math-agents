import Dec30IXConeSparse

/-! A gap in the leading coefficients at a pure-monomial endpoint. -/
namespace ThreeCubesResearch.IX.Monomial

open Polynomial

/-- A coefficient comparison as in Cone, allowing degrees up to n
and a nonzero root of multiplicity at least n-r in a leading component.
The auxiliary polynomial has degree at most its order divided by w. -/
theorem sparse {K : Type*} [Field K] [CharZero K]
    {f : K[X]} {a : K} {m r z : ℕ}
    {w ξ B O I M J : ℝ}
    (ha : a ≠ 0) (hf : f ≠ 0) (hd : (X-C a)^m ∣ f)
    (hdg : f.natDegree ≤ m+r+z)
    (hw : 0 < w) (hb : 0 ≤ B) (ho : 0 ≤ O)
    (hi : (r:ℝ)*w+B+O ≤ I) (hi' : I ≤ ((m:ℝ)+r)*w)
    (hz : (z:ℝ)*w ≤ ξ) (hj : ξ ≤ J)
    (hgap : B+O < M →
      ∀ i : ℕ, I+ξ-M < i*w → i*w ≤ I+ξ-O-B → f.coeff i=0) :
    M < J+B+O+((r:ℝ)+1)*w := by
  by_contra! hm
  have hx : 0 ≤ ξ := le_trans (by positivity : 0 ≤ (z:ℝ)*w) hz
  have hr : 0 ≤ (r:ℝ)*w := by positivity
  have hm' : B+O < M := by linarith
  have hmm : m ≤ f.natDegree := by
    simpa using natDegree_le_of_dvd hd hf
  let t := f.natDegree-m
  have hdeg : f.natDegree = m+t := by unfold t; omega
  have ht : (t : ℝ) ≤ r+z := by exact_mod_cast (by omega : t ≤ r+z)
  have ht' := mul_le_mul_of_nonneg_right ht hw.le
  have htop := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr hmm) hw.le
  have h := Cone.weighted_gap ha hf hd hdeg hw
    (L:=I+ξ-M) (U:=I+ξ-O-B) (by linarith) (by linarith) (hgap hm')
  linarith

/-- The first entries are single monomials. If the order of
the determinant exceeds that of the left first entry then their
orders are equal. -/
theorem equal_order {r s f g M : ℝ}
    (hf : min r f = 0) (hg : min s g = 0) (hh : r < M)
    (hdet : r+g ≠ s+f → M = min (r+g) (s+f)) :
    r=s := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hr : 0 ≤ r := by rw [← hf]; exact min_le_left _ _
    have hg' : g = 0 := by rcases min_choice s g with a|a <;> linarith
    have hh' : 0 ≤ f := by rw [← hf]; exact min_le_right _ _
    have h' : r+g < s+f := by linarith
    rw [hdet h'.ne, min_eq_left h'.le] at hh
    linarith
  · have hs : 0 ≤ s := by rw [← hg]; exact min_le_left _ _
    have hf' : f = 0 := by rcases min_choice r f with a|a <;> linarith
    have hh' : 0 ≤ g := by rw [← hg]; exact min_le_right _ _
    have h' : s+f < r+g := by linarith
    rw [hdet h'.ne', min_eq_right h'.le] at hh
    linarith

/-- The equality of the leading products forces all X-indices
of the right residual to be at most one. -/
theorem fit {K : Type*} [Field K] {f g : K[X]} {a : ℕ}
    (hf : f.natDegree ≤ a+1) (h : f=X^a*g) :
    g.natDegree ≤ 1 := by
  by_cases hg : g=0
  · simp [hg]
  · rw [h,natDegree_mul (by simp) hg,natDegree_X_pow] at hf
    omega

#print axioms sparse
#print axioms equal_order
#print axioms fit

end ThreeCubesResearch.IX.Monomial

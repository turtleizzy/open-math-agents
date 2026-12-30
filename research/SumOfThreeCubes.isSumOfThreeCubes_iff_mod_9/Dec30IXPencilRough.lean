import Dec30IXPencilInterval

/-! Two nearby balanced powers suffice for the logarithmic run estimates, with explicit error terms. -/
namespace ThreeCubesResearch.IX.Pencil

noncomputable def bill (q u v w z Z x : ℝ) :=
  (2/3)*(Z + deficit q x) - max 0 (z + x + min q x - resid u v w x)

/-- All lengths have the same logarithmic units. 'eps' bounds the gap
error against the first scale, without rescaling the other variables. -/
structure Rough (a e q b ρ u v w z Z ε : ℝ) : Prop where
  pos : 0 ≤ ε
  len : 10000*ε ≤ e
  small : 10^12*ε ≤ a
  bound : q ≤ e
  contact : e/4 - 102*ε ≤ q
  initial : 0 ≤ Z
  loss : z ≤ 100*ε
  f₀ : 5*e/4 - 2*ε ≤ u
  f₁ : e/4 - 2*ε ≤ v
  f₂ : 0 ≤ w
  first : ∃ x, |x-e/4| ≤ 2*ε ∧ bill q u v w z Z x ≤ b
  second : ∃ x, |x-q| ≤ 2*ε ∧ bill q u v w z Z x ≤ b
  pole : resid u v w q ≤ ρ
  arch : ρ + 2*b ≤ a/4

namespace Rough

variable {a e q b ρ u v w z Z ε : ℝ} (r : Rough a e q b ρ u v w z Z ε)

include r

theorem denominator : e/10 ≤ b := by
  obtain ⟨x,hx,h⟩ := r.first
  rw [abs_le] at hx
  have hf : e/2 - 6*ε ≤ resid u v w x := by
    rw [resid,le_min_iff,le_min_iff]
    exact ⟨by linarith [r.f₀,r.len,r.pos],by linarith [r.f₁,r.pos],
      by linarith [r.f₂,r.pos]⟩
  have ht : e/4-102*ε ≤ min q x := le_min r.contact (by linarith [r.pos])
  have hg : max 0 (z + x + min q x - resid u v w x) ≤ 110*ε := by
    exact max_le (by linarith [r.pos]) (by linarith [r.loss,min_le_right q x])
  rw [bill,deficit] at h
  linarith [r.initial,r.len,r.pos]

theorem contact_price : e/4 - q/2 - 212*ε ≤ b := by
  obtain ⟨x,hx,h⟩ := r.second
  rw [abs_le] at hx
  have hf : e/4+q-106*ε ≤ resid u v w x := by
    rw [resid,le_min_iff,le_min_iff]
    exact ⟨by linarith [r.f₀,r.bound,r.pos],by linarith [r.f₁,r.pos],
      by linarith [r.f₂,r.contact]⟩
  have ht : q-2*ε ≤ min q x := le_min (by linarith [r.pos]) (by linarith)
  have hg : max 0 (z + x + min q x - resid u v w x) ≤ q-e/4+210*ε := by
    exact max_le (by linarith [r.contact,r.pos]) (by linarith [r.loss,min_le_left q x,r.pos])
  rw [bill,deficit] at h
  linarith [r.initial,r.pos]

theorem order : e/4+q-106*ε ≤ ρ := by
  apply le_trans _ r.pole
  rw [resid,le_min_iff,le_min_iff]
  exact ⟨by linarith [r.f₀,r.bound,r.pos],by linarith [r.f₁,r.pos],
    by linarith [r.f₂,r.pos,r.contact]⟩

theorem length : e ≤ 334/1000*a := by
  linarith [r.order,r.arch,r.contact_price,r.small,r.pos]

end Rough

#print axioms Rough.denominator
#print axioms Rough.contact_price
#print axioms Rough.order
#print axioms Rough.length

end ThreeCubesResearch.IX.Pencil

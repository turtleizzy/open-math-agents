import Mathlib

/-! Logarithmic constraints on an unchanged quadratic law with no initial precision deficit. -/
namespace ThreeCubesResearch.IX.Pencil

def resid (u v w x : ℝ) := min u (min (v+x) (w+2*x))

noncomputable def deficit (q x : ℝ) := min q x - x/4

def loss (q u v w x : ℝ) := max 0 (x + min q x - resid u v w x)

/-- The limiting inequalities, with p-adic orders measured in the
same units as the logarithms. -/
structure Run (a e q b ρ u v w : ℝ) : Prop where
  len : 0 ≤ e
  bound : q ≤ e
  order : 0 ≤ w
  height : loss q u v w e ≤ deficit q e
  price : ∀ x, 0 ≤ x → x ≤ e → (2/3)*deficit q x - loss q u v w x ≤ b
  pole : resid u v w q ≤ ρ
  arch : ρ + 2*b ≤ a/4

namespace Run

variable {a e q b ρ u v w : ℝ} (r : Run a e q b ρ u v w)

include r

theorem contact : e/4 ≤ q ∧ (5/4)*e ≤ u ∧ e/4 ≤ v := by
  have h := r.height
  rw [loss,deficit,min_eq_left r.bound,resid] at h
  obtain ⟨hl,hr⟩ := max_le_iff.mp h
  have ha := min_le_left u (min (v+e) (w+2*e))
  have hb := (min_le_right u (min (v+e) (w+2*e))).trans (min_le_left (v+e) (w+2*e))
  constructor
  · linarith
  constructor <;> linarith

theorem quarter : loss q u v w (e/4) = 0 := by
  obtain ⟨h1,h2,h3⟩ := r.contact
  have h4 : e/4 + e/4 ≤ resid u v w (e/4) := by
    simp only [resid,le_min_iff]
    exact ⟨by linarith [r.len],by linarith,by linarith [r.order]⟩
  rw [loss,min_eq_right h1,max_eq_left]
  linarith

theorem denominator : e/8 ≤ b := by
  have h := r.price (e/4) (by linarith [r.len]) (by linarith [r.len])
  rw [r.quarter,deficit,min_eq_right r.contact.1] at h
  linarith

theorem at_contact : e/4 + q ≤ resid u v w q := by
  obtain ⟨h1,h2,h3⟩ := r.contact
  simp only [resid,le_min_iff]
  exact ⟨by linarith [r.bound],by linarith,by linarith [r.order]⟩

theorem second_price : e/4 - q/2 ≤ b := by
  have h := r.price q (by linarith [r.len,r.contact.1]) r.bound
  have hL : loss q u v w q ≤ q-e/4 := by
    rw [loss,min_self]
    exact max_le (by linarith [r.contact.1]) (by linarith [r.at_contact])
  rw [deficit,min_self] at h
  linarith

theorem length : 3*e ≤ a := by
  linarith [r.second_price,r.pole,r.at_contact,r.arch]

end Run

theorem quadratic_cross {h x b₁ b₂ V₁ V₂ z₁ z₂ : ℝ}
    (h1 : V₁ ≤ h/4-z₁) (h2 : V₂ ≤ (h+x)/4-z₂)
    (cross : h-max z₁ z₂ ≤ h/2+x+V₁+V₂-min b₁ b₂) :
    (h/4-z₁-V₁) + ((h+x)/4-z₂-V₂) + min z₁ z₂ + min b₁ b₂ ≤ 5*x/4 ∧
    min z₁ z₂ + min b₁ b₂ ≤ 5*x/4 := by
  rcases le_total z₁ z₂ with h|h
  · rw [min_eq_left h]
    rw [max_eq_right h] at cross
    constructor <;> linarith
  · rw [min_eq_right h]
    rw [max_eq_left h] at cross
    constructor <;> linarith

theorem cannot_touch {a₁ e₁ q₁ b₁ ρ₁ u₁ v₁ w₁ a₂ e₂ q₂ b₂ ρ₂ u₂ v₂ w₂ : ℝ}
    (r₁ : Run a₁ e₁ q₁ b₁ ρ₁ u₁ v₁ w₁)
    (r₂ : Run a₂ e₂ q₂ b₂ ρ₂ u₂ v₂ w₂)
    (x₁ : 0 < e₁) (x₂ : 0 < e₂) (touch : min b₁ b₂ ≤ 0) : False := by
  rcases min_le_iff.mp touch with h|h
  · linarith [r₁.denominator]
  · linarith [r₂.denominator]

#print axioms Run.contact
#print axioms Run.denominator
#print axioms Run.at_contact
#print axioms Run.length
#print axioms quadratic_cross
#print axioms cannot_touch

end ThreeCubesResearch.IX.Pencil

import Dec30LBCalc

/-! Cramer coefficients after dividing by the exact index of the congruence lattice. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

theorem volume (f : Profile M P) (pos : 0 < q) (good : q.Coprime M)
    (u : along P q U) (v : along P q V) (w : along P q W) :
    (q:ℤ)^2 ∣ det U V W := by
  obtain ⟨T,e⟩ := f.unit q pos good
  exact FX.Rigid.triple_line (near.multiple u e) (near.multiple v e) (near.multiple w e)

structure Coordinates (W U V Y : Vec) (q : ℕ) (c a x y : ℤ) : Prop where
  vol : det W U V = (q:ℤ)^2*c
  eqn : c • Y = a • W + x • U + y • V

theorem coordinates (f : Profile M P) (pos : 0 < q) (good : q.Coprime M)
    (w : along P q W) (u : along P q U) (v : along P q V) (e : along P q Y) :
    ∃ c a x y, Coordinates W U V Y q c a x y := by
  obtain ⟨c,g⟩ := volume f pos good w u v
  obtain ⟨a,g₁⟩ := volume f pos good e u v
  obtain ⟨x,g₂⟩ := volume f pos good w e v
  obtain ⟨y,g₃⟩ := volume f pos good w u e
  refine ⟨c,a,x,y,g,?_⟩
  ext i
  have j := cramer W U V Y i
  rw [g,g₁,g₂,g₃] at j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ (by positivity : (q:ℤ)^2 ≠ 0)
  linear_combination j

theorem unit_cancel (e : dot X Y ≡ 1 [ZMOD (p:ℤ)])
    (u : ∀ i, (p:ℤ) ∣ c * Y i) : (p:ℤ) ∣ c := by
  have h := dvd_add (dvd_add (dvd_mul_of_dvd_right (u 0) (X 0))
    (dvd_mul_of_dvd_right (u 1) (X 1))) (dvd_mul_of_dvd_right (u 2) (X 2))
  have t := dvd_add h (dvd_mul_of_dvd_right e.dvd c)
  convert t using 1
  all_goals first | rfl | (unfold dot;ring)

#print axioms coordinates
#print axioms unit_cancel

end
end ThreeCubesResearch.LB

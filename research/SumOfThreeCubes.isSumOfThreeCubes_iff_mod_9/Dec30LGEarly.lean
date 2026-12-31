import Dec30LGOpening

/-! A long run of the same short direction at powers of two forces a long gap between the first two minima. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


open Finset
variable {N : Vec} {a c u v H B R : ℤ} {i : Fin 3}

variable {f g l z o J M D P : ℕ} {A E F G : Vec} {x y w : ℤ}

variable {C₀ : ℤ} {R₀ W₀ V₀ : ℕ}

variable {P₀ : Vec} {d₀ q₀ B₀ m₀ : ℤ}


theorem early_partner (f : SCrit.First (Slice N G q₀) V) (p : 0 < k)
    (x : Slice N G (q₀*2^k) V) (t : Slice N G (q₀*2^k) W) :
    ∃ a : ℤ, ∃ R, Slice N G q₀ R ∧ W=a • V+(2:ℤ)^k • R := by
  obtain ⟨⟨u,X,e⟩,v⟩ := x
  obtain ⟨⟨z,Y,w⟩,d⟩ := t
  obtain ⟨a,b,r⟩ := odd_amplify (first_odd f p e) k z
  let R := b • G+q₀ • (Y-a • X)
  have l : W=a • V+(2:ℤ)^k • R := by
    rw [w,e]
    funext i
    simp [R]
    linear_combination G i*r
  refine ⟨a,R,⟨⟨b,Y-a • X,rfl⟩,?_⟩,l⟩
  rw [l] at d
  apply mul_left_cancel₀ (by positivity : (2:ℤ)^k ≠ 0)
  simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at v d ⊢
  linear_combination d-a*v

theorem early_gap (f : SCrit.Gap (Slice N G q₀) V 100) (p : 0 < k)
    (x : Slice N G (q₀*2^k) V) : SCrit.Gap (Slice N G (q₀*2^k)) V (2^k*(100-1)) := by
  apply f.strong (Slice.stable _ _ _) (A:=1) (by positivity) (by decide) x (one_smul _ _)
  · intro y g
    rw [one_smul]
    exact early_partner f.toFirst p x g
  exact fun _ g => by rw [one_smul];exact g.down

theorem late_gap (p : 0 < k) (u : Clear N G q₀ k)
    (f : SCrit.Gap (Slice N G (q₀*2^k)) V 100)
    (e : V=c • G+(q₀*2^k) • X) (d : (2:ℤ)^k ∣ c) :
    ∃ W, SCrit.Gap (Slice N G q₀) W (2^k*(100-1)) := by
  obtain ⟨a,rfl⟩ := d
  let W := a • G+q₀ • X
  have z : (2:ℤ)^k • W=V := by
    rw [e]
    funext j
    simp [W]
    ring
  refine ⟨W,u.opening p f z ⟨⟨a,X,rfl⟩,?_⟩⟩
  have l := f.mem.2
  rw [←z] at l
  apply mul_left_cancel₀ (by positivity : (2:ℤ)^k ≠ 0)
  simp only [dot,Pi.smul_apply,smul_eq_mul] at l ⊢
  linear_combination l

#print axioms early_gap
#print axioms late_gap

end
end ThreeCubesResearch.LG

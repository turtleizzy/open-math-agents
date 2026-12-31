import Dec30LGPartner

/-! A shortest direction divisible by a whole dyadic step would produce a wide gap at its predecessor. -/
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


theorem Slice.up (w : Slice N G q₀ W) (d₀ : ℤ) : Slice N G (q₀*d₀) (d₀ • W) := by
  refine ⟨w.1.up d₀,?_⟩
  have d := w.2
  simp [dot] at d ⊢
  linear_combination d₀*d

theorem Slice.down (w : Slice N G (q₀*d₀) W) : Slice N G q₀ W :=
  ⟨w.1.down,w.2⟩

theorem not_half (f : SCrit.First (Slice N G q₀) V)
    (w : Slice N G q₀ W) (e : V=(2:ℤ) • W) : False := by
  have z : W ≠ 0 := fun l => f.ne (by rw [e,l,smul_zero])
  have u := f.shortest _ w z
  rw [e,sc_sz,abs_of_pos (by decide : (0:ℤ) < 2)] at u
  linarith only [u,sz_pos z]

theorem last_not (f : SCrit.First (Slice N G (q₀*2^k)) V)
    (p : 0 < k) (e : (2:ℤ)^k • X=V) : ¬Slice N G (q₀*2) X := by
  intro w
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have t := w.up (2^j)
  rw [mul_assoc,←pow_succ'] at t
  apply not_half f t
  rw [smul_smul,←pow_succ',e]

theorem Clear.opening (u : Clear N G q₀ k) (p : 0 < k)
    (f : SCrit.Gap (Slice N G (q₀*2^k)) V 100)
    (e : (2:ℤ)^k • X=V) (x : Slice N G q₀ X) :
    SCrit.Gap (Slice N G q₀) X (2^k*(100-1)) := by
  refine f.strong (Slice.stable _ _ _) (by positivity) (by positivity) x e
    (fun y h => ?_) (fun _ g => g.up _)
  obtain ⟨a,W,w,l⟩ := u.partner p x (last_not f.toFirst p e) h
  refine ⟨a,W,w,?_⟩
  rw [l,smul_add,←e,smul_smul,smul_smul,mul_comm _ a]

theorem first_odd (f : SCrit.First (Slice N G q₀) V) (p : 0 < k)
    (e : V=a • G+(q₀*2^k) • X) : ¬(2:ℤ) ∣ a := by
  rintro ⟨c,rfl⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  let U := c • G+(q₀*2^j) • X
  have z : V=(2:ℤ) • U := by
    rw [e,pow_succ]
    funext i
    simp [U]
    ring
  apply not_half f _ z
  exact ⟨⟨c,(2:ℤ)^j • X,by rw [smul_smul]⟩,by
    have h := f.mem.2
    rw [z] at h
    simp [dot] at h ⊢
    linarith⟩

#print axioms Clear.opening
#print axioms first_odd

end
end ThreeCubesResearch.LG

import Dec30LFMinimum

/-! A single compatible row for four prime classes with an explicit two-thirds loss on every additional factor. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


open QC.Kit
variable {ι : Type} {κ : ℕ → ι}

variable {s : ℕ}

omit [NeZero q] in
theorem Faces.lift (f : (q:ℤ)^2 ∣ cube X-n) (u : Faces n C q X)
    (c : 0 < C) (p : 0 < q) :
    ∃ Y, Fiber n q X Y ∧ sz Y^3 ≤ 72*48^3*C*(q:ℤ)^4 := by
  let : NeZero q := ⟨p.ne'⟩
  by_cases h : 48^3*C ≤ (q:ℤ)^2
  · have a := checks_of_faces u c f dvd_rfl
    have k : (q:ℤ) ∣ n-cube (red q X) := by
      apply red_level
      rw [←neg_sub]
      exact dvd_neg.mpr ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans f)
    obtain ⟨Y,d,r,t⟩ := a.recover k (red_small p _) (by positivity) h
    refine ⟨Y,⟨(red_eq d).trans (red_down dvd_rfl X),r⟩,t.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  obtain ⟨Y,r,d⟩ := coarse_fiber f p
  refine ⟨Y,r,(pow_le_pow_left₀ (sz_nonneg _) d 3).trans ?_⟩
  rw [show ((q:ℤ)^2)^3=(q:ℤ)^2*(q:ℤ)^4 by ring]
  exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

def Estimate (K : ℤ) (κ : ℕ → ι) (T : ℕ → Vec) :=
  ∀ D s : ℕ, Block κ D → 0 < s →
    sz (T (D*s))^3 ≤ K*(s:ℤ)^2*(↑(D*s:ℕ):ℤ)^4

theorem Blocks.estimate (a : Blocks n C κ T) (nz : n ≠ 0) :
    ∃ U, DyadicCount.Row n U ∧ Estimate (72*48^3*loss n C) κ U := by
  obtain ⟨U,f,y⟩ := smaller_row a.row
  refine ⟨U,f,?_⟩
  intro D s b p
  have g := Nat.mul_pos b.pos p
  have l := loss_pos nz a.pos
  obtain ⟨Y,h,k⟩ := (a.faces nz b p).lift (a.row.precise _ g) (by positivity) g
  apply (pow_le_pow_left₀ (sz_nonneg _) ((y _ g).2 Y h) 3).trans
  exact k.trans (le_of_eq (by ring))

theorem mixed_four (h : GoodTarget n) :
    Fintype.card (QC.Kit.Ray 2) ≤ 4 ∧
    ∃ (κ : ℕ → QC.Kit.Ray 2) (K : ℤ) (U : ℕ → Vec),
      0 < K ∧ DyadicCount.Row n U ∧ Estimate K κ U := by
  obtain ⟨f,C,T,a⟩ := four_blocks h
  obtain ⟨U,k,t⟩ := a.estimate h.1
  exact ⟨ray_card 2,f,_,U,by have l := loss_pos h.1 a.pos;positivity,k,t⟩

#print axioms Faces.lift
#print axioms mixed_four

end
end ThreeCubesResearch.LF

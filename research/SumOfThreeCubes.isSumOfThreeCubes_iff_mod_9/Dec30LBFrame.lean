import Dec30LBEscape

/-! Complete any nonzero ray to a quantitatively bounded independent triple. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

def frameCost (A : ℕ) : ℕ := 64*(100*A^2)^3

theorem perp (e : W ≠ 0) :
    ∃ X : Vec, X ≠ 0 ∧ ∀ Y : Vec, cross W Y = 0 → dot X Y = 0 := by
  obtain ⟨i,h⟩ := exists_coord e
  fin_cases i
  · refine ⟨![-W 1,W 0,0],fun u => h (congrFun u 1),fun Y t => ?_⟩
    have r := congrFun t 2
    simp [cross] at r
    simp [dot];linarith
  · refine ⟨![0,-W 2,W 1],fun u => h (congrFun u 2),fun Y t => ?_⟩
    have r := congrFun t 0
    simp [cross] at r
    simp [dot];linarith
  · refine ⟨![W 2,0,-W 0],fun u => h (congrFun u 0),fun Y t => ?_⟩
    have r := congrFun t 1
    simp [cross] at r
    simp [dot];linarith

theorem make_frame (f : Profile M P) (p : 0 < q) (cp : q.Coprime M)
    (pa : 0 < A) (nw : W ≠ 0)
    (gap : ∀ X, along P q X → X ≠ 0 → (q:ℤ)^2 ≤ (A:ℤ)*sz X^3) :
    ∃ U V, along P q U ∧ along P q V ∧ det W U V ≠ 0 ∧
      sz U^3 ≤ (frameCost A:ℤ)*q^2 ∧ sz V^3 ≤ (frameCost A:ℤ)*q^2 := by
  obtain ⟨F,u⟩ := f.unit q p cp
  obtain ⟨L,lp,lo,hi⟩ := cube_root q (by exact_mod_cast p)
  have t (X) (w : along P q X) (z : X ≠ 0) : (q:ℤ)^2 ≤ ((A:ℤ)*sz X)^3 := by
    rw [mul_pow]
    exact (gap X w z).trans (mul_le_mul_of_nonneg_right (le_self_pow₀
      (by omega : 1 ≤ (A:ℤ)) (by decide)) (pow_nonneg (sz_nonneg _) _))
  let _ : NeZero q := ⟨p.ne'⟩
  have l (X : Vec) (h : sz X ≤ G A*L^2) : sz X^3 ≤ (frameCost A:ℤ)*q^2 := by
    apply (pow_le_pow_left₀ (sz_nonneg _) h 3).trans
    have k := pow_le_pow_left₀ (by positivity) hi 2
    unfold frameCost G
    push_cast
    linarith [mul_le_mul_of_nonneg_left k (show 0 ≤ (A:ℤ)^6 by positivity)]
  have pick := avoid u t (by positivity) lp lo hi
  obtain ⟨X,nx,i⟩ := perp nw
  obtain ⟨U,w,h,o⟩ := pick X nx
  obtain ⟨V,v,b,e⟩ := pick (cross W U) (fun j => o (i _ j))
  exact ⟨U,V,w,v,e,l U h,l V b⟩

#print axioms make_frame

end
end ThreeCubesResearch.LB

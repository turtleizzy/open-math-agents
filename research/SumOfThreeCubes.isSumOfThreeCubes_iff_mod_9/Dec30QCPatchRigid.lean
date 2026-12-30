import Dec30QCPatchSignal

/-! Three small affine observations either have a common integral cubic solution or have rank at most two even with their constant terms. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

variable {u : Vec} {a b : ℤ}

def Concur (n : ℤ) (U V W : Vec) (a b c : ℤ) :=
  ∃ P, cube P=n ∧ dot U P=a ∧ dot V P=b ∧ dot W P=c

theorem center_solution (d : det U V W ≠ 0) (e : center U V W a b c=det U V W • u)
    (l : cube u=n) : Concur n U V W a b c := by
  obtain ⟨x,y,z⟩ := center_dot U V W a b c
  rw [e] at x y z
  refine ⟨u,l,mul_left_cancel₀ d ?_,mul_left_cancel₀ d ?_,mul_left_cancel₀ d ?_⟩
  · simp only [dot,Pi.smul_apply,smul_eq_mul] at x ⊢
    linear_combination x
  · simp only [dot,Pi.smul_apply,smul_eq_mul] at y ⊢
    linear_combination y
  · simp only [dot,Pi.smul_apply,smul_eq_mul] at z ⊢
    linear_combination z

theorem Signal.rigid (e : Signal T (Z^95) K U a) (f : Signal T (Z^95) K V b)
    (g : Signal T (Z^95) K W c) (j : Frame X R Z) (k : 6*K^3 ≤ (R:ℤ))
    (nc : ∀ z : ℤ, z^3 ≠ n) (row : Row n T) (l : 10*n.natAbs^2 ≤ X)
    (gr : ∀ q : ℕ, R < q → sz (T q)^3 ≤ (X:ℤ)*q^4) :
    Concur n U V W a b c ∨ (det U V W=0 ∧ center U V W a b c=0) := by
  obtain ⟨x,y⟩ := e.bounds f g
  have t := e.tests f g
  by_cases h : det U V W=0
  · refine Or.inr ⟨h,?_⟩
    ext i
    apply j.force
    · intro m p q
      simpa [h] using t m p (q.trans j.range) i
    · exact ((coord _ _).trans (y.trans k)).trans (le_self_pow₀ j.one (by decide))
  · have w : 1*(det U V W).natAbs ≤ R := by
      rw [one_mul]
      have v := x.trans k
      rw [← Int.natCast_natAbs] at v
      exact_mod_cast v
    have s : Screen n T (det U V W) (center U V W a b c) 1 X R Z :=
      ⟨j,row,gr,t,y.trans k,w,l,by decide,h,nc⟩
    obtain ⟨P,eP,lP⟩ := s.point
    exact Or.inl (center_solution h eP lP)

#print axioms Signal.rigid

end
end Patch

end ThreeCubesResearch.QC

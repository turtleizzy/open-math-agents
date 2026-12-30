import Dec30QCReturnRadicalSize

/-! Assemble the three coordinate recoveries into one small rational approximation. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Simple (W : Vec) : Prop where
  nz : ∀ j, W j ≠ 0
  ne : ∀ j k, j ≠ k → W j ≠ W k

structure Slope (n t : ℤ) (p i h : ℕ) (W U : Vec) : Prop where
  nn : n ≠ 0
  hn : Fit p h n
  ht : Fit p h t
  hw : Box p h W
  simple : Simple W
  unit : ∃ R, dot R W=1
  level : cube U ≡ n [ZMOD (p:ℤ)^i]
  plane : dot W U=t
  match_grad : Near p i (n • W) (t • Grad U)

theorem Slope.tn (s : Slope n t p i h W U) (k : h < i) : t ≠ 0 := by
  intro z
  obtain ⟨R,e⟩ := s.unit
  have u := s.match_grad.dot R
  rw [MeshContact.dot_scale,e,mul_one,z,zero_smul,show dot R 0=0 by simp [dot]] at u
  exact s.nn (s.hn.cut k (Int.modEq_zero_iff_dvd.mp u))

theorem Slope.single (s : Slope n t p i h W U) (y : 0 < h) (k : 20*h < i)
    (j : Fin 3) :
    ∃ D X : ℤ, D ≠ 0 ∧ Fit p (20*h) D ∧ Fit p (20*h) X ∧ X ≡ D*U j [ZMOD (p:ℤ)^i] := by
  have m : U j^3+U (j+1)^3+U (j+2)^3=cube U := by
    rcases (show j=0 ∨ j=1 ∨ j=2 from (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j)
      with rfl|rfl|rfl
    · rfl
    · change U 1^3+U 2^3+U 0^3=_
      unfold cube;ring
    · change U 2^3+U 0^3+U 1^3=_
      unfold cube;ring
  have z : U j^3+U (j+1)^3+U (j+2)^3 ≡ n [ZMOD (p:ℤ)^i] := m.symm ▸ s.level
  exact recover_single s.hn s.ht (s.hw j) (s.hw (j+1)) (s.hw (j+2)) y k
    s.nn (s.tn (by omega)) (s.simple.nz _)
    (s.simple.ne _ _ ((by decide : ∀ j : Fin 3, j ≠ j+1) _))
    (s.simple.ne _ _ ((by decide : ∀ j : Fin 3, j ≠ j+2) _)) z
    (s.match_grad _) (s.match_grad _) (s.match_grad _)

theorem Slope.raw (s : Slope n t p i h W U) (ph : 0 < h) (k : 20*h < i) :
    ∃ A D, Raw p i (60*h) U A D := by
  obtain ⟨a,x,pa,fa,fx,xa⟩ := s.single ph k 0
  obtain ⟨b,y,pb,fb,fy,yb⟩ := s.single ph k 1
  obtain ⟨c,z,pc,fc,fz,zc⟩ := s.single ph k 2
  let A : Vec := ![b*c*x,a*c*y,a*b*z]
  refine ⟨A,a*b*c,mul_ne_zero (mul_ne_zero pa pb) pc,((fa.mul fb).mul fc).mono (by omega),
    fun j => ?_,fun j => ?_⟩
  · fin_cases j
    · exact ((fb.mul fc).mul fx).mono (by omega)
    · exact ((fa.mul fc).mul fy).mono (by omega)
    · exact ((fa.mul fb).mul fz).mono (by omega)
  · fin_cases j
    · change b*c*x ≡ a*b*c*U 0 [ZMOD _]
      rw [show a*b*c*U 0=b*c*(a*U 0) by ring]
      exact xa.mul_left _
    · change a*c*y ≡ a*b*c*U 1 [ZMOD _]
      rw [show a*b*c*U 1=a*c*(b*U 1) by ring]
      exact yb.mul_left _
    · change a*b*z ≡ a*b*c*U 2 [ZMOD _]
      rw [mul_assoc (a*b) c]
      exact zc.mul_left _

#print axioms Slope.raw

end
end Return

end ThreeCubesResearch.QC

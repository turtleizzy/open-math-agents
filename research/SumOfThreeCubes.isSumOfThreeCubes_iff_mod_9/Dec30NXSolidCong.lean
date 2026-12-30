import Dec30NXSolidPatch

/-! Congruences of Eisenstein integers in the basis one and omega. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

structure EqE (m : ℤ) (X Y : Eis) : Prop where
  re : X.re ≡ Y.re [ZMOD m]
  im : X.im ≡ Y.im [ZMOD m]

namespace EqE

variable {m n a b : ℤ} {X Y Z U V W : Eis}

theorem refl (m : ℤ) (X : Eis) : EqE m X X := ⟨Int.ModEq.refl _,Int.ModEq.refl _⟩

theorem symm (h : EqE m X Y) : EqE m Y X := ⟨h.re.symm,h.im.symm⟩

theorem trans (h : EqE m X Y) (i : EqE m Y Z) : EqE m X Z :=
  ⟨h.re.trans i.re,h.im.trans i.im⟩

theorem of_dvd (d : n∣m) (h : EqE m X Y) : EqE n X Y :=
  ⟨h.re.of_dvd d,h.im.of_dvd d⟩

theorem add (h : EqE m X Y) (i : EqE m U V) : EqE m (X+U) (Y+V) :=
  ⟨h.re.add i.re,h.im.add i.im⟩

theorem sub (h : EqE m X Y) (i : EqE m U V) : EqE m (X-U) (Y-V) :=
  ⟨h.re.sub i.re,h.im.sub i.im⟩

theorem mul (h : EqE m X Y) (i : EqE m U V) : EqE m (X*U) (Y*V) :=
  ⟨(h.re.mul i.re).add ((h.im.mul_left (-1)).mul i.im),
   ((h.re.mul i.im).add (h.im.mul i.re)).add ((h.im.mul_left (-1)).mul i.im)⟩

theorem pow (h : EqE m X Y) (j : ℕ) : EqE m (X^j) (Y^j) := by
  induction j with
  | zero => simpa using refl m 1
  | succ j ih => simpa only [pow_succ] using ih.mul h

theorem mul_left (s : Eis) (h : EqE m X Y) : EqE m (s*X) (s*Y) := (refl _ _).mul h

theorem mul_right (s : Eis) (h : EqE m X Y) : EqE m (X*s) (Y*s) := h.mul (refl _ _)

theorem cast (h : a ≡ b [ZMOD m]) : EqE m a b :=
  ⟨by simpa using h,by simp [Int.ModEq]⟩

theorem norm (h : EqE m X Y) : X.norm ≡ Y.norm [ZMOD m] := by
  rw [norm_formula,norm_formula]
  exact ((h.re.pow 2).sub (h.re.mul h.im)).add (h.im.pow 2)

theorem mark' (h : EqE m X Y) : mark X ≡ mark Y [ZMOD m] := h.re.add h.im

theorem norm3' (D : Eis) (p : EqE m X U) (q : EqE m Y V) (r : EqE m Z W) :
    EqE m (norm3 D X Y Z) (norm3 D U V W) :=
  (((p.pow 3).add ((q.pow 3).mul_left D)).add ((r.pow 3).mul_left (D^2))).sub
    (((p.mul_left _).mul q).mul r)

theorem crt' (h : IsCoprime m n) (X Y : Eis) :
    ∃ Z : Eis, EqE m X Z ∧ EqE n Y Z := by
  obtain ⟨a,v,w⟩ := crt h X.re Y.re
  obtain ⟨b,i,j⟩ := crt h X.im Y.im
  exact ⟨⟨a,b⟩,⟨v,i⟩,⟨w,j⟩⟩

theorem joint (h : IsCoprime m n) (i : EqE m X Y) (j : EqE n X Y) :
    EqE (m*n) X Y := ⟨merge h i.re j.re,merge h i.im j.im⟩

#print axioms norm3'
#print axioms crt'
end EqE

end Solid

end ThreeCubesResearch.NX

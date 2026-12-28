import Dec29FiniteSize

/-! Eliminating two variables from a linear equation and three squares modulo any integer. -/
namespace ThreeCubesResearch.FiniteLift

def R (s A B C : ℤ) := s^3+A-B-C

def Q (s A B C : ℤ) := R s A B C^2 + 4*s^3*A - 4*B*C

variable {s A B C m x y z : ℤ}

theorem eliminate (h : x+y+z=s)
    (a : s*x^2 ≡ A [ZMOD m]) (b : s*y^2 ≡ B [ZMOD m]) (c : s*z^2 ≡ C [ZMOD m]) :
    4*s^2*R s A B C*x ≡ Q s A B C [ZMOD m] := by
  have k : R s A B C - 2*s^2*x ≡ 2*s*y*z [ZMOD m] := by
    have e := ((((Int.ModEq.refl (s^3)).add a.symm).sub b.symm).sub c.symm).sub
      (Int.ModEq.refl (2*s^2*x))
    apply e.trans
    rw [←h]
    unfold Int.ModEq
    congr 1
    ring
  have g : (R s A B C-2*s^2*x)^2 ≡ 4*(B*C) [ZMOD m] := by
    have e := k.pow 2
    rw [show (2*s*y*z)^2=4*((s*y^2)*(s*z^2)) by ring] at e
    exact e.trans ((b.mul c).mul_left 4)
  have e := (((Int.ModEq.refl (R s A B C^2)).add (a.mul_left (4*s^3))).sub g)
  rw [show R s A B C^2 + 4*s^3*(s*x^2) - (R s A B C-2*s^2*x)^2 =
    4*s^2*R s A B C*x by ring,show 4*(B*C) = 4*B*C by ring] at e
  exact e

theorem exceptional (h : R s A B C=0) (j : Q s A B C=0) :
    s^3=B ∨ s^3=C := by
  unfold Q at j
  rw [h] at j
  unfold R at h
  have e : (s^3-B)*(s^3-C)=0 := by
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination 4*s^3*h - j
  exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp

variable {D : ℤ}

theorem bounds (d : 10 ≤ D) (hs : Small D 4 s)
    (ha : Small D 4 A) (hb : Small D 4 B) (hc : Small D 4 C) :
    Small D 15 (R s A B C) ∧ Small D 32 (Q s A B C) := by
  have r : Small D 15 (R s A B C) := (((hs.pow 3).add ha).sub hb).sub hc
  have t := Small.num d (by decide : |(4:ℤ)| ≤ 10)
  exact ⟨r,((r.pow 2).add ((t.mul (hs.pow 3)).mul ha)).sub ((t.mul hb).mul hc)⟩

#print axioms eliminate
#print axioms exceptional

end ThreeCubesResearch.FiniteLift

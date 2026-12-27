import Dec27ReciprocalGlobal

/-! Exact integral matching at a rational slope. Two divisibilities suffice. -/
namespace ThreeCubesResearch.ReciprocalPlane
open SumOfThreeCubes

variable {a b c e d w l n u v : ℤ}

def twists (d a c w b e l : ℤ) : Prop :=
  (w*a)^3+b^3=d*l^3 ∧ (w*c)^3+e^3=d^2*l^3

theorem twists.scaled (hp : twists d a c w b e l) (hw : w≠0) (hl : l≠0) (u v : ℤ) :
    (w*x a b c e u v)^3 + y a b c e u v ^ 3 + (l*z a b c e d u v)^3 =
      w^3*l^3*H a c d ^ 2*(u^3+d*v^3) := by
  have hb : (w*c*l)^3+(e*l)^3=(d*l^3)^2 := by linear_combination l^3*hp.2
  have h := diagonal hp.1 hb (l*u) v
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hw) (pow_ne_zero 6 hl))
  unfold x y z H at h ⊢
  linear_combination h

theorem twists.matching (hp : twists d a c w b e l) (hw : w≠0) (hl : l≠0)
    (hh : H a c d≠0) (hn : u^3+d*v^3=n*H a c d)
    (hx : l*H a c d ∣ x a b c e u v) (hz : w*H a c d ∣ z a b c e d u v) :
    ∃ X Y Z : ℤ, x a b c e u v=l*H a c d*X ∧ y a b c e u v=w*l*H a c d*Y ∧
      z a b c e d u v=w*H a c d*Z ∧ n=X^3+Y^3+Z^3 := by
  obtain ⟨X,hX⟩ := hx
  obtain ⟨Z,hZ⟩ := hz
  have h := hp.scaled hw hl u v
  rw [hX,hZ,hn] at h
  have he : y a b c e u v ^ 3=(w*l*H a c d)^3*(n-X^3-Z^3) := by
    linear_combination h
  obtain ⟨Y,hY⟩ := (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp
    (show (w*l*H a c d)^3 ∣ y a b c e u v ^ 3 from ⟨_,he⟩)
  refine ⟨X,Y,Z,hX,hY,hZ,?_⟩
  rw [hY] at he
  apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero (mul_ne_zero hw hl) hh))
  linear_combination -he

theorem sufficient (hp : twists d a c w b e l) (hw : w≠0) (hl : l≠0)
    (hh : H a c d≠0) (hn : u^3+d*v^3=n*H a c d)
    (hx : l*H a c d ∣ x a b c e u v) (hz : w*H a c d ∣ z a b c e d u v) :
    IsSumOfThreeCubes n := by
  obtain ⟨X,Y,Z,_,_,_,he⟩ := hp.matching hw hl hh hn hx hz
  exact ⟨X,Y,Z,he⟩

#print axioms sufficient
#print axioms twists.matching
end ThreeCubesResearch.ReciprocalPlane

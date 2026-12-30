import Dec30AxesDen

/-! Use both coordinates of a primitive direction to propagate the linear congruence. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {P : ℕ} {a d : Sample} {w z r s L U V C : ℤ}

theorem two_coordinates (h : Along (B:ℤ) r s (Ladder.scaled C (bare a w)))
    (u : (B:ℤ)∣L*w-(U*a.x+V*a.y)) (p : IsCoprime a.x a.y) :
    (B:ℤ)∣C*(L*s-U*C-V*r) := by
  let R := L*s-U*C-V*r
  have m := scalar_line (L:=L) (U:=U) (V:=V) h
  have f : (B:ℤ)∣R*a.x := (dvd_sub_right (dvd_mul_of_dvd_right u C)).mp m
  have g : (B:ℤ)∣C*a.y-r*a.x := h.fst
  have k : (B:ℤ)∣R*C*a.y := by
    rw [show R*C*a.y=R*(C*a.y-r*a.x)+r*(R*a.x) by ring]
    exact dvd_add (dvd_mul_of_dvd_right g _) (dvd_mul_of_dvd_right f _)
  obtain ⟨i,j,t⟩ := p
  change (B:ℤ)∣C*R
  rw [show C*R=(i*C)*(R*a.x)+j*(R*C*a.y) by linear_combination -C*R*t]
  exact dvd_add (dvd_mul_of_dvd_right f _) (dvd_mul_of_dvd_right k _)

theorem spread (e : Den A W B P) (p : IsCoprime a.x a.y)
    (big : Tag A W B (bare a w)) (small : Tag A W B (bare d z))
    (u : (B:ℤ)∣L*w-(U*a.x+V*a.y)) :
    (B:ℤ)∣(P:ℤ)^2*(L*z-(U*d.x+V*d.y)) := by
  obtain ⟨v,hv⟩ := e.ref
  have y := two_coordinates (uniform hv big) u p
  have q := scalar_line (L:=L) (U:=U) (V:=V) (uniform hv small)
  obtain ⟨i,t⟩ := y
  obtain ⟨j,o⟩ := q
  exact ⟨(P:ℤ)*j+i*d.x,by linear_combination (P:ℤ)*o+d.x*t⟩

#print axioms spread

end ThreeCubesResearch.Axes

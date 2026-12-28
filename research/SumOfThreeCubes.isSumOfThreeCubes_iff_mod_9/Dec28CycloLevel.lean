import Dec28CycloPower

/-! A genuine three-cube representation supplies the backward divisibility after scaling. -/
namespace ThreeCubesResearch.CycloGap

variable {P D A G n l p r W x y z : ℤ}

theorem automatic (h : r*W=F P D p) (e : P*x=A*p+l*E P D p W)
    (f : x^3 ≡ n [ZMOD p]) :
    p ∣ n*P^3*r^3-l^3*P^9 := by
  have g : r*P*x ≡ l*P^3 [ZMOD p] := by
    symm
    refine Int.modEq_iff_dvd.mpr ⟨r*A-l*D^3*p^2,?_⟩
    linear_combination r*e+l*mul_F h
  have v := f.mul_left ((r*P)^3)
  have w := (v.symm.trans (show (r*P)^3*x^3 ≡ (l*P^3)^3 [ZMOD p] by
    rw [←mul_pow];exact g.pow 3)).symm.dvd
  rw [show n*P^3*r^3-l^3*P^9=(r*P)^3*n-(l*P^3)^3 by ring]
  exact w

theorem to_point (h : r*W=F P D p) (e : P*x=A*p+l*E P D p W)
    (f : x^3+y^3+z^3=n) (u : y+z=p) :
    let Q := n*P^3
    Point (Q*P) (Q*D) (Q*A) n l (Q^5*l^3*P^9) p (Q^2*r) W x (y-z) := by
  intro Q
  have c : x^3 ≡ n [ZMOD p] := by
    refine Int.modEq_iff_dvd.mpr ⟨y^2-y*z+z^2,?_⟩
    rw [←f,←u];ring
  obtain ⟨d,hd⟩ := automatic h e c
  constructor
  · unfold F at h ⊢
    linear_combination Q^2*h
  · refine ⟨Q^5*d,?_⟩
    change Q*r^3-l^3*P^9=p*d at hd
    linear_combination Q^5*hd
  · rw [show E (Q*P) (Q*D) p W=Q*E P D p W by unfold E L;ring]
    linear_combination Q*e
  rw [←u,←f];ring

#print axioms to_point

end ThreeCubesResearch.CycloGap

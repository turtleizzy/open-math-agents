import Dec27IDWeightCube

/-! Pure cubic determinant weights of trace six and norm nine degenerate. -/

namespace ThreeCubesResearch.IDWeight

theorem split_zero {T U V : ℚ} (h : T^3=U*V*(U+V)) : T=0 := by
  by_contra ht
  have hp := (show U*V*(U+V)≠0 by rw [← h]; exact pow_ne_zero _ ht)
  have hu := left_ne_zero_of_mul (left_ne_zero_of_mul hp)
  have hv := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
  have hd := right_ne_zero_of_mul hp
  obtain ⟨a,b,ha,hb,_⟩ := cube_classes (x:=U/(U+V)) (y:=V/(U+V))
    (p:=T/(U+V)) (k:=0) (by push_cast; field_simp; ring) (by
      field_simp
      linear_combination -h)
  have ha0 : a ≠ 0 := fun e => div_ne_zero hu hd (by simpa [e] using ha)
  have hb0 : b ≠ 0 := fun e => div_ne_zero hv hd (by simpa [e] using hb)
  apply (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) a b 1 ha0 hb0 one_ne_zero
  rw [← ha,← hb]
  field_simp

theorem hesse {a b : ℚ} (h : a^3+b^3=1+6*a*b) : a*b=0 := by
  let T := a+b-1
  have ht : T=0 := split_zero (U:=3*a-T) (V:=3*b-T) (by
    dsimp [T]
    linear_combination 3*h)
  dsimp [T] at ht
  linear_combination ((a^2-a*b+b^2+a+b+1)*ht - h)/9

theorem pure {d B C : ℚ} (h : 8+d*B^3+d^2*C^3-3*d*2*B*C=9) :
    (B=0 ∨ C=0) ∧ ∃ u : ℚ, d=u^3 := by
  obtain ⟨a,b,ha,hb,hp⟩ := cube_classes (x:=d*B^3) (y:=d^2*C^3)
    (p:=d*B*C) (k:=6) (by push_cast; linear_combination h) (by ring)
  have hab : a*b=0 := hesse (by rw [←ha,←hb]; linear_combination h+6*hp)
  have hd : d≠0 := by intro e; norm_num [e] at h
  rw [hab] at hp
  rcases mul_eq_zero.mp hp with hB|hC
  · have he := (mul_eq_zero.mp hB).resolve_left hd
    refine ⟨Or.inl he,d*C,?_⟩
    rw [he] at h
    linear_combination -d*h
  · have he : d*B^3=1 := by rw [hC] at h; linear_combination h
    refine ⟨Or.inr hC,d*B^2,?_⟩
    linear_combination -d*(d*B^3+1)*he

#print axioms split_zero
#print axioms hesse
#print axioms pure

end ThreeCubesResearch.IDWeight

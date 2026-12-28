import Dec27IDPencilQuartic

/-! Two rational substitutions produce a point whose first coordinate is
a square, with the same doubled abscissa. -/
namespace ThreeCubesResearch.ID.Pencil

def Curve (x y : ℚ) : Prop := x≠0 ∧ y≠0 ∧ x*y^2=x^2+6*x-72
def D (y : ℚ) := (y^4-12*y^2+324)/(4*y^2)

variable {x y : ℚ}

theorem positive (h : Curve x y) : ∃ t : ℚ, 0<t ∧ Curve t y := by
  obtain ⟨hx,hy,he⟩ := h
  rcases lt_or_gt_of_ne hx with hn|hp
  · have hpos : (0:ℚ)< -72/x := div_pos_of_neg_of_neg (by norm_num) hn
    refine ⟨_,hpos,hpos.ne',hy,?_⟩
    field_simp
    linear_combination -he
  exact ⟨x,hp,hx,hy,he⟩

private theorem choices {w : ℚ} {a : ℤ} (hx : 0<x)
    (ha : a ∣ 6) (hw : x=a*w^2) :
    x=w^2 ∨ x=2*w^2 ∨ x=3*w^2 ∨ x=6*w^2 := by
  rcases representatives ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num at hw <;> first | solve | tauto | nlinarith [sq_nonneg w]

theorem forbidden (h : Curve x y) (w : ℚ) (hw : x=2*w^2) : False := by
  have he := h.2.2
  rw [hw] at he
  obtain ⟨_,_,_,cp,h'⟩ := clear (t:=w*y) (w:=w) (a:=2) (c:=6) (b:= -36)
    (by push_cast; linear_combination he/2)
  exact firstTwo cp h'

theorem change (h : Curve x y) :
    ∃ u : ℚ, Curve (6*x*u^2) (18/y) ∧ D (18/y)=D y := by
  obtain ⟨hx,hy,he⟩ := h
  have H : x*y^2=(x-6)*(x+12) := by linear_combination he
  have hn : (x-6)*(x+12)≠0 := H ▸ mul_ne_zero hx (pow_ne_zero _ hy)
  have h6 := left_ne_zero_of_mul hn
  have h12 := right_ne_zero_of_mul hn
  refine ⟨y/(x-6),⟨?_,div_ne_zero (by norm_num) hy,?_⟩,?_⟩
  · exact mul_ne_zero (mul_ne_zero (by norm_num) hx) (pow_ne_zero _ (div_ne_zero hy h6))
  · have hh : 6*x*(y/(x-6))^2=6*(x+12)/(x-6) := by
      field_simp
      linear_combination H
    rw [hh]
    field_simp
    ring_nf
    linear_combination -1944*H
  · unfold D
    field_simp
    ring

theorem chooseSquare (h : Curve x y) :
    ∃ u v : ℚ, Curve (u^2) v ∧ D v=D y := by
  obtain ⟨t,ht,ht'⟩ := positive h
  obtain ⟨a,w,ha,hw⟩ := squareClasses (x:=t) (Y:=y) (c:=6) (k:= -72)
    (by decide) (by push_cast;linear_combination ht'.2.2)
  rcases choices ht ha hw with e|e|e|e
  · exact ⟨w,y,e ▸ ht',rfl⟩
  · exact (forbidden ht' w e).elim
  · obtain ⟨u,hu,_⟩ := change ht'
    exact (forbidden hu (3*w*u) (by rw [e];ring)).elim
  · obtain ⟨u,hu,hD⟩ := change ht'
    have he : 6*t*u^2=(6*w*u)^2 := by rw [e];ring
    exact ⟨6*w*u,18/y,he ▸ hu,hD⟩

theorem otherSquare (hx : 0<x) (he : x*y^2=x^2-12*x+324) :
    ∃ w : ℚ, x=w^2 := by
  obtain ⟨a,w,ha,hw⟩ := squareClasses (x:=x) (Y:=y) (c:= -12) (k:=324)
    (by decide) (by push_cast;linear_combination he)
  rcases choices hx ha hw with e|e|e|e
  · exact ⟨w,e⟩
  · rw [e] at he
    obtain ⟨_,_,_,cp,h'⟩ := clear (t:=w*y) (w:=w) (a:=2) (c:= -12) (b:=162)
      (by push_cast;linear_combination he/2)
    exact (secondTwo cp h').elim
  · rw [e] at he
    obtain ⟨_,_,_,cp,h'⟩ := clear (t:=w*y) (w:=w) (a:=3) (c:= -12) (b:=108)
      (by push_cast;linear_combination he/3)
    exact (secondThree cp h').elim
  · rw [e] at he
    obtain ⟨_,_,_,cp,h'⟩ := clear (t:=w*y) (w:=w) (a:=6) (c:= -12) (b:=54)
      (by push_cast;linear_combination he/6)
    exact (secondSix cp h').elim

#print axioms chooseSquare
#print axioms otherSquare
end ThreeCubesResearch.ID.Pencil

import Dec29GridDetNegative
import Dec29GridDetPositive

/-! An absolute norm test without an exceptional noncube level. -/
namespace ThreeCubesResearch.GridDet

def size (n a b c : ℚ) :=
  2*(tracePart n a b c)^2+25*n^2*(a^3-n*b^3)^2

variable {n b c : ℚ} {a : ℤ}

theorem minus (hn : n≠0) (ha : a≠0)
    (h : (a:ℚ)^3-n*b^3=1) (hr : tracePart n a b c= -n) :
    a=1 ∧ b=0 ∧ c^3= -n := by
  unfold tracePart at hr
  have ha' : (a:ℚ)≠0 := by exact_mod_cast ha
  have he : (a:ℚ)^3*(2*(c*b/a^2)^3-9*(c*b/a^2)+2)=2-9*(c*b/a^2) := by
    field_simp
    linear_combination b^3*hr+(-9*c*b*a+2*(a:ℚ)^3+n*b^3)*h
  have hh := rational ha he
  rw [hh] at he
  have hs : (a:ℚ)=1 := by
    apply (show Odd 3 by decide).pow_injective
    linear_combination he/2
  have he' : a=1 := by exact_mod_cast hs
  subst a
  simp [hn] at h
  subst b
  refine ⟨rfl,rfl,?_⟩
  push_cast at hr
  linear_combination hr/2

theorem signs {X : ℚ} {r : ℤ} (hn : n≠0)
    (h : 2*X^2+25*n^2*(r:ℚ)^2=27*n^2) :
    (r=1 ∨ r= -1) ∧ (X=n ∨ X= -n) := by
  have hr : r≠0 := by
    intro e
    rw [e,Int.cast_zero] at h
    apply (show ¬IsSquare (54:ℚ) by norm_num)
    refine ⟨2*X/n,?_⟩
    field_simp
    linear_combination -2*h
  have hs : (r:ℚ)^2<4 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg n)
    linarith only [h,sq_nonneg X,sq_pos_of_ne_zero hn]
  have hi : r^2<4 := by exact_mod_cast hs
  have hp : r=1 ∨ r= -1 := by
    by_contra he
    rcases lt_or_gt_of_ne hr with h1|h1
    · nlinarith [show r≤ -2 by omega]
    · nlinarith [show 2≤r by omega]
  refine ⟨hp,sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
  rcases hp with rfl|rfl <;> push_cast at h <;> linear_combination h/2

theorem unit (hn : n≠0) (hcube : ∀ t : ℚ, t^3≠n)
    (h : (a:ℚ)^3-n*b^3=1)
    (hr : tracePart n a b c=n ∨ tracePart n a b c= -n) :
    a=1 ∧ b=0 ∧ c=0 := by
  have ha : a≠0 := by
    rintro rfl
    have hb : b≠0 := by rintro rfl; norm_num at h
    apply hcube (-1/b)
    field_simp
    push_cast at h
    linear_combination h
  rcases hr with h1|h1
  · exact plus hn ha h h1
  obtain ⟨_,_,hc⟩ := minus hn ha h h1
  exact (hcube (-c) (by linear_combination -hc)).elim

theorem rigid (hn : n≠0) (hcube : ∀ t : ℚ, t^3≠n)
    (hi : ∃ j : ℤ, (a:ℚ)^3-n*b^3=j)
    (h : size n a b c=27*n^2) :
    (a=1 ∨ a= -1) ∧ b=0 ∧ c=0 := by
  obtain ⟨r,hr⟩ := hi
  unfold size at h
  rw [hr] at h
  obtain ⟨h1,h2⟩ := signs hn h
  rcases h1 with rfl|rfl
  · obtain ⟨e,hb,hc⟩ := unit hn hcube (by simpa using hr : (a:ℚ)^3-n*b^3=1) h2
    exact ⟨Or.inl e,hb,hc⟩
  have hh : ((-a:ℤ):ℚ)^3-n*(-b)^3=1 := by
    push_cast at hr ⊢
    linear_combination -hr
  have he : tracePart n (-a:ℤ) (-b) (-c) = -tracePart n a b c := by
    unfold tracePart
    push_cast
    ring
  obtain ⟨e,hb,hc⟩ := unit (c:=-c) hn hcube hh (by
    rw [he]; rcases h2 with k|k <;> simp [k])
  exact ⟨Or.inr (by omega),neg_eq_zero.mp hb,neg_eq_zero.mp hc⟩

#print axioms minus
#print axioms signs
#print axioms unit
#print axioms rigid

end ThreeCubesResearch.GridDet

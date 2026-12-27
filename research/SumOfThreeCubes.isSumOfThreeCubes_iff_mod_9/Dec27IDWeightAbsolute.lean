import Dec27IDWeightMinus

/-! A single absolute norm value and its exceptional cube class. -/
namespace ThreeCubesResearch.IDWeight

def scalar (n a b c : ℚ) :=
  (realPart n a b c)^2+3751*n^2*(a^3-n*b^3)^2

private theorem bound {n X : ℚ} {r : ℤ} (hn : n≠0)
    (h : X^2+3751*n^2*(r:ℚ)^2=10976*n^2) :
    (r=1 ∨ r= -1) ∧ (X=85*n ∨ X= -85*n) := by
  have hr : r≠0 := by
    intro h0
    rw [h0,Int.cast_zero] at h
    apply (show ¬ IsSquare (10976:ℚ) by norm_num)
    refine ⟨X/n,?_⟩
    field_simp
    linear_combination -h
  have hs : (r:ℚ)^2<4 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg n)
    linarith only [h,sq_nonneg X,sq_pos_of_ne_zero hn]
  have hs' : r^2<4 := by exact_mod_cast hs
  have hp : r=1 ∨ r= -1 := by
    by_contra! he
    rcases lt_or_gt_of_ne hr with e|e
    · nlinarith [show r≤ -2 by omega]
    · nlinarith [show 2≤r by omega]
  refine ⟨hp,?_⟩
  rw [show -85*n= -(85*n) by ring]
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rcases hp with rfl|rfl <;> push_cast at h <;> linear_combination h

private theorem solve_one {n b c : ℚ} {a : ℤ} (hn : n≠0)
    (hcube : ∀ t : ℚ, t^3≠n)
    (h : (a:ℚ)^3-n*b^3=1)
    (hr : realPart n a b c=85*n ∨ realPart n a b c= -85*n) :
    a=1 ∧ b=0 ∧ (c=0 ∨ c^3= -85*n) := by
  rcases hr with hr|hr
  · obtain ⟨ha,hb,hc⟩ := plus_test hn h hr
    exact ⟨ha,hb,Or.inl hc⟩
  have ha : a≠0 := by
    rintro rfl
    have hb : b≠0 := by intro e; norm_num [e] at h
    apply hcube (-1/b)
    field_simp
    push_cast at h
    linear_combination h
  obtain ⟨ha,hb,hc⟩ := minus_test hn ha h hr
  exact ⟨ha,hb,Or.inr hc⟩

theorem solve {n b c : ℚ} {a : ℤ} (hn : n≠0) (hcube : ∀ t : ℚ, t^3≠n)
    (hint : ∃ m : ℤ, n*b^3=m)
    (h : scalar n a b c=10976*n^2) :
    (a=1 ∨ a= -1) ∧ b=0 ∧ (c=0 ∨ c^3= -85*n*a) := by
  obtain ⟨m,hm⟩ := hint
  have he : (a:ℚ)^3-n*b^3=↑(a^3-m:ℤ) := by push_cast; rw [hm]
  unfold scalar at h
  rw [he] at h
  obtain ⟨hs,hr⟩ := bound hn h
  rcases hs with e|e
  · rw [e,Int.cast_one] at he
    obtain ⟨ha,hb,hc⟩ := solve_one hn hcube he hr
    exact ⟨Or.inl ha,hb,by simpa [ha] using hc⟩
  · rw [e] at he
    push_cast at he
    have he' : ((-a:ℤ):ℚ)^3-n*(-b)^3=1 := by push_cast; linear_combination -he
    have hh : realPart n (-a:ℤ) (-b) (-c)= -realPart n a b c := by
      unfold realPart; push_cast; ring
    obtain ⟨ha,hb,hc⟩ := solve_one hn hcube he' (c:=-c) (by rw [hh];rcases hr with e|e <;> [right;left] <;> linarith)
    have ha' : a= -1 := by omega
    refine ⟨Or.inr ha',by simpa using hb,?_⟩
    rcases hc with hc|hc
    · left; simpa using hc
    right
    rw [ha'];push_cast;linear_combination -hc

#print axioms solve

end ThreeCubesResearch.IDWeight

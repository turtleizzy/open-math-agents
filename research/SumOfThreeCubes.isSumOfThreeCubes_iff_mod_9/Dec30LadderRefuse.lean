import Dec30LadderPropagate

/-! A fixed linear formula on the upper sample contradicts the lower modulus test. -/
namespace ThreeCubesResearch.Ladder

open Stride RootBarrier Block Switch

variable {p b E X Y e : ℕ} {A W Z : Vec} {L U V : ℤ} {d a : Sample}

def fee (C L U V : ℤ) (b p : ℕ) :=
  |C| *(L+(|U| +|V|))*width (order b) p

theorem fee_nn (C : ℤ) (l : 0< L) (U V : ℤ) (b p : ℕ) : 0≤ fee C L U V b p := by
  have := width_pos (order b) p
  unfold fee
  positivity

theorem prohibit (pb : 0< b) (l : 0< L) (c : coeff A 0≠0)
    (u : Unavailable b A W E X (fee (coeff A 0) L U V b p)) (q : Recorded A W E p b X d)
    {z : ℤ} (h : Mark A W (X^(depth b)) d.x d.y z)
    (k : (↑(X^(depth b):ℕ):ℤ)∣|coeff A 0| *(L*z-(U*d.x+V*d.y))) : False := by
  let C := |coeff A 0|
  have cp : 0< C := abs_pos.mpr c
  have nx : d.x≠0 := fun eq => q.unit (by rw [eq];exact dvd_zero _)
  have hn := height_nn d
  have sub : C*(L+(|U| +|V|))*height d ≤ fee (coeff A 0) L U V b p*(X:ℤ)^(side b) := by
    unfold fee
    rw [mul_assoc _ (width _ _)]
    exact mul_le_mul_of_nonneg_left q.high (by positivity)
  have base := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (show 0≤ |U| +|V| by positivity)
      (a:=L)) cp.le) hn).trans sub
  refine u (Or.inl nx) h (G:=C*L) (k:=C*(U*d.x+V*d.y))
    (scale_eqs pb).2.2.2.2 (costs pb).2 (Nat.coprime_one_right E)
    (by simp) (by simp) (by positivity) ?_ ?_ ?_ ?_
  · rw [←Nat.cast_pow,show C*(U*d.x+V*d.y)-C*L*z= -(C*(L*z-(U*d.x+V*d.y))) by ring]
    exact dvd_neg.mpr k
  · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans base
  · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans base
  · rw [abs_mul,abs_of_pos cp]
    apply le_trans _ sub
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ cp.le
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,add_mul,add_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))

theorem refuse (hp : p.Prime) (pb : 0< b) (l : 0< L) (c : coeff A 0≠0)
    (u : Unavailable b A W E X (fee (coeff A 0) L U V b p))
    (eq : X^(depth b)=p^e) (y : Y=X*X) (r : Room (coeff A 0) p b E X)
    (q : Recorded A W E p b X d) (t : Recorded A Z E p b Y a)
    (mod : ∀ i, (↑(X^(depth b):ℕ):ℤ)∣W i-Z i)
    (law : L*a.k=a.g*(U*a.x+V*a.y)) : False := by
  have e : Y^(depth b)=X^(depth b)*X^(depth b) := by rw [y,mul_pow]
  have tg : a.g≤(↑(X^(depth b):ℕ):ℤ) := by
    have xn := r.two
    obtain ⟨k,w⟩ := scales pb
    have ex : (E:ℤ)≤ X := (le_mul_of_one_le_right (by positivity)
      (width_pos (order b) p)).trans r.extra
    apply t.gb.trans
    rw [y,Nat.cast_mul,Nat.cast_pow,mul_pow]
    apply (mul_le_mul_of_nonneg_right ex (by positivity)).trans
    rw [←pow_add,←pow_succ']
    exact pow_le_pow_right₀ (by omega) (by unfold cap depth;omega)
  obtain ⟨w,wt,wc⟩ := upper_line hp eq e t.tag mod t.gp tg law
  obtain ⟨z,mk,_⟩ := q.tag.lift
  exact prohibit pb l c u q mk (propagate (t.unitAt hp eq) wt (bare_tag q.tag.lat mk) wc)

#print axioms refuse

end ThreeCubesResearch.Ladder

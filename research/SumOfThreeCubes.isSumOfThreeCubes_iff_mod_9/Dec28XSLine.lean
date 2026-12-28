import Dec28XSArithmetic

/-!
A short integral direction on the line through a fixed integral vector.
The tangent and the cube-sum equation imply integral recovery even at
a multiple root of the intersection polynomial.
-/
namespace ThreeCubesResearch.XS

set_option maxHeartbeats 1000000 in
theorem short_table {a b c : ℤ} (ha : |a|≤2) (hb : |b|≤2) (hc : |c|≤2) :
    (a^3+b^3+c^3=0 → (a=0 ∧ b = -c) ∨ (b=0 ∧ c = -a) ∨ (c=0 ∧ a = -b)) ∧
    (a^3+b^3+c^3≠0 → 9∣a^3+b^3+c^3 →
       (0≤a ∧ 0≤b ∧ 0≤c) ∨ (a≤0 ∧ b≤0 ∧ c≤0)) := by
  obtain ⟨a₀,a₁⟩ := abs_le.mp ha
  obtain ⟨b₀,b₁⟩ := abs_le.mp hb
  obtain ⟨c₀,c₁⟩ := abs_le.mp hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num

theorem line_zero {x y z t : ℚ_[2]} {n b U V W : ℤ}
    (hb : b ≠ 0) (dy : DInt y)
    (ex : x=U) (ey : y=V+b*t) (ez : z=W-b*t)
    (ev : b*y^2-b*z^2=0) (h : x^3+y^3+z^3=n) : Represented n := by
  have hsq : y^2=z^2 := by
    apply mul_left_cancel₀ (by exact_mod_cast hb : (b:ℚ_[2]) ≠ 0)
    exact sub_eq_zero.mp ev
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he|he
  · have sum : ZInt (2^1*y) := by
      refine ⟨V+W,?_⟩
      push_cast
      linear_combination -he - ey - ez
    have yi := recover_integer dy 1 sum
    exact recover_all ⟨U,ex.symm⟩ yi (by rwa [← he]) h
  · rw [ex,he] at h
    have eq : (U:ℚ_[2])^3=n := by linear_combination h
    have eq' : U^3=n := by exact_mod_cast eq
    exact ⟨U,0,0,by simp [eq']⟩

theorem short_den {f : ℤ} {t : ℚ} (hf : f ≠ 0) (hb : |f| ≤ 24)
    (h : (t.den:ℤ)^2 ∣ f) : 9 ∣ f ∨ ∃ m : ℤ, (4:ℚ)*t=m := by
  have bound := Int.le_of_dvd (abs_pos.mpr hf) ((dvd_abs ..).mpr h)
  have d : t.den=1 ∨ t.den=2 ∨ t.den=3 ∨ t.den=4 := by
    by_contra! h
    have hh : (5:ℤ) ≤ t.den := by have := t.den_pos; omega
    have := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 5) hh 2
    linarith
  have em := Rat.mul_den_eq_num t
  rcases d with h₁|h₂|h₃|h₄
  · exact Or.inr ⟨4*t.num,by rw [h₁] at em; push_cast at em ⊢; linear_combination 4*em⟩
  · exact Or.inr ⟨2*t.num,by rw [h₂] at em; push_cast at em ⊢; linear_combination 2*em⟩
  · exact Or.inl (by rw [h₃] at h; norm_num at h; exact h)
  · exact Or.inr ⟨t.num,by rw [h₄] at em; push_cast at em; linear_combination em⟩

theorem short_coord {x : ℚ_[2]} {t : ℚ} {a U m : ℤ}
    (dx : DInt x) (ex : x=U+a*(t:ℚ_[2])) (hm : (4:ℚ)*t=m) : ZInt x := by
  have h : 4*(t:ℚ_[2])=m := by exact_mod_cast hm
  refine recover_integer dx 2 ⟨4*U+a*m,?_⟩
  push_cast
  rw [ex,← h]
  ring

theorem signed_coord {x : ℚ_[2]} {t : ℚ} {a U : ℤ}
    (ex : x=U+a*(t:ℚ_[2])) (ha : (a:ℚ)*(U+a*t)^2=0) : ZInt x := by
  rcases mul_eq_zero.mp ha with h|h
  · have h' : a=0 := by exact_mod_cast h
    exact ⟨U,by rw [ex,h']; simp⟩
  · have h' : (U:ℚ)+a*t=0 := sq_eq_zero_iff.mp h
    exact ⟨0,by rw [ex]; exact_mod_cast h'.symm⟩

theorem signed_vanish {a b c : ℤ} {x y z : ℚ}
    (s : (0≤a ∧ 0≤b ∧ 0≤c) ∨ (a≤0 ∧ b≤0 ∧ c≤0))
    (he : a*x^2+b*y^2+c*z^2=0) :
    (a:ℚ)*x^2=0 ∧ (b:ℚ)*y^2=0 ∧ (c:ℚ)*z^2=0 := by
  rcases s with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · have hx := mul_nonneg (by exact_mod_cast ha : (0:ℚ)≤a) (sq_nonneg x)
    have hy := mul_nonneg (by exact_mod_cast hb : (0:ℚ)≤b) (sq_nonneg y)
    have hz := mul_nonneg (by exact_mod_cast hc : (0:ℚ)≤c) (sq_nonneg z)
    exact ⟨by linarith,by linarith,by linarith⟩
  · have hx := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha : (a:ℚ)≤0) (sq_nonneg x)
    have hy := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hb : (b:ℚ)≤0) (sq_nonneg y)
    have hz := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc : (c:ℚ)≤0) (sq_nonneg z)
    exact ⟨by linarith,by linarith,by linarith⟩

/-- Rank one. The point in dyadic integers lies on the integral line in
the indicated direction, which is also tangent to the level. -/
theorem line {x y z t : ℚ_[2]} {n a b c U V W : ℤ}
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2)
    (nv : a≠0 ∨ b≠0 ∨ c≠0)
    (dx : DInt x) (dy : DInt y) (dz : DInt z)
    (ex : x=U+a*t) (ey : y=V+b*t) (ez : z=W+c*t)
    (ev : a*x^2+b*y^2+c*z^2=0) (h : x^3+y^3+z^3=n) : Represented n := by
  have table := short_table ha hb hc
  by_cases e : a^3+b^3+c^3=0
  · rcases table.1 e with ⟨a0,e'⟩|⟨b0,e'⟩|⟨c0,e'⟩
    · refine line_zero (b:=b) (U:=U) (V:=V) (W:=W) (t:=t) (by omega) dy ?_ ey ?_ ?_ h
      · simpa [a0] using ex
      · rw [e',Int.cast_neg]
        linear_combination ez
      · rw [a0,e',Int.cast_zero,Int.cast_neg] at ev
        rw [e',Int.cast_neg]
        linear_combination ev
    · refine line_zero (x:=y) (y:=z) (z:=x) (b:=c) (U:=V) (V:=W) (W:=U) (t:=t)
        (by omega) dz ?_ ez ?_ ?_ (by linear_combination h)
      · simpa [b0] using ey
      · rw [e',Int.cast_neg]
        linear_combination ex
      · rw [b0,e',Int.cast_zero,Int.cast_neg] at ev
        rw [e',Int.cast_neg]
        linear_combination ev
    · refine line_zero (x:=z) (y:=x) (z:=y) (b:=a) (U:=W) (V:=U) (W:=V) (t:=t)
        (by omega) dx ?_ ex ?_ ?_ (by linear_combination h)
      · simpa [c0] using ez
      · rw [e',Int.cast_neg]
        linear_combination ey
      · rw [c0,e',Int.cast_zero,Int.cast_neg] at ev
        rw [e',Int.cast_neg]
        linear_combination ev
  let f := a^3+b^3+c^3
  let g := a^2*U+b^2*V+c^2*W
  let k := a*U^2+b*V^2+c*W^2
  let d := U^3+V^3+W^3-n
  have et : (f:ℚ_[2])*t^3+3*g*t^2+3*k*t+d=0 := by
    dsimp [f,g,k,d]
    push_cast
    rw [ex,ey,ez] at h
    linear_combination h
  have dt : (f:ℚ_[2])*t^2+2*g*t+k=0 := by
    dsimp [f,g,k]
    push_cast
    rw [ex,ey,ez] at ev
    linear_combination ev
  obtain ⟨r,rfl⟩ := rational_root t f g k d e et dt
  have er : (f:ℚ)*r^3+3*g*r^2+3*k*r+d=0 := by
    apply Rat.cast_injective (α:=ℚ_[2])
    push_cast
    exact et
  have dr : (f:ℚ)*r^2+2*g*r+k=0 := by
    apply Rat.cast_injective (α:=ℚ_[2])
    push_cast
    exact dt
  rcases short_den e (cube_bound ha hb hc) (double_den r f g k d er dr) with h9|⟨m,hm⟩
  · have et' : (a:ℚ)*(U+a*r)^2+b*(V+b*r)^2+c*(W+c*r)^2=0 := by
      dsimp [f,g,k] at dr
      push_cast at dr
      linear_combination dr
    obtain ⟨hr,hs,ht⟩ := signed_vanish (table.2 e h9) et'
    exact recover_all (signed_coord ex hr) (signed_coord ey hs) (signed_coord ez ht) h
  · exact recover_all (short_coord dx ex hm) (short_coord dy ey hm) (short_coord dz ez hm) h

#print axioms line
end ThreeCubesResearch.XS

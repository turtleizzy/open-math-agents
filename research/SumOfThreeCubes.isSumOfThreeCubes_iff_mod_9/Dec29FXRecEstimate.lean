import Dec29FXRecSigns

/-! Additive defect bounds and the gap to adjacent squares for
the reciprocal sequence in Dec29FXReciprocal.md. -/

namespace ThreeCubesResearch.FX.Rec

variable {a u n H Y A U N V : ℤ}

theorem cubic_bound (ha : 1 ≤ A) (hu : 2*A ≤ U)
    (hn : N ≤ A) (e : U^3 ≤ N + A^3 + 3*A*U*V) :
    U^2 ≤ 6*A*V := by
  have p : 8*A^3 ≤ U^3 := by
    calc
      _ = (2*A)^3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by omega) hu _
  have r : A ≤ A^3 := by
    have s : 1 ≤ A^2 := by nlinarith
    nlinarith
  apply le_of_mul_le_mul_right _ (show 0<U by omega)
  nlinarith

theorem cubic_abs (e : n = a^3+u^3+3*a*u*Y) :
    |u|^3 ≤ |n| + |a|^3 + 3*|a| * |u| * |Y| := by
  have t := abs_sub (n-a^3) (3*a*u*Y)
  rw [show n-a^3-3*a*u*Y=u^3 by rw [e];ring,abs_pow,abs_mul,abs_mul,abs_mul,
    show |(3:ℤ)|=3 by decide] at t
  have v := abs_sub n (a^3)
  rw [abs_pow] at v
  omega

def factor (H : ℤ) := 400*(H+2)

structure Big (H A U V : ℤ) : Prop where
  h : 0 < H
  a : H < A
  u : 2*A ≤ U
  p : A^5 ≤ U^2
  k : factor H*A^2 ≤ U
  v : U^2 ≤ 6*A*V

theorem get_big (h : 0 < H) (hn : 1 < |n|)
    (x : factor H^2 + |n| + H ≤ |a|)
    (y : |a|^5 ≤ |u|^2) (e : n=a^3+u^3+3*a*u*Y) :
    Big H |a| |u| |Y| := by
  have s : 0 ≤ factor H^2 := sq_nonneg _
  have a0 := abs_nonneg a
  have t : factor H*|a|^2 ≤ |u| := by
    apply le_of_pow_le_pow_left₀ (show 2≠0 by decide) (abs_nonneg _)
    calc
      _ = factor H^2*|a|^4 := by ring
      _ ≤ |a| * |a|^4 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ = |a|^5 := by ring
      _ ≤ _ := y
  have k : 2 ≤ factor H := by unfold factor;omega
  have b : 2*|a| ≤ |u| := by
    have p := mul_le_mul_of_nonneg_right k (sq_nonneg |a|)
    have q : 1 ≤ |a| := by omega
    nlinarith only [p,t,q]
  exact ⟨h,by omega,b,y,t,cubic_bound (by omega) b (by omega) (cubic_abs e)⟩

theorem Big.defect (b : Big H A U V) : (3*A)^4 ≤ 486*V := by
  obtain ⟨h,a,_,p,_,v⟩ := b
  apply le_of_mul_le_mul_right _ (show 0<A by omega)
  nlinarith only [p,v]

theorem Big.gap (b : Big H A U V) : 50*(H+2)*A*U < V := by
  obtain ⟨h,a,u,_,k,v⟩ := b
  apply lt_of_mul_lt_mul_left _ (show 0≤6*A by omega)
  calc
    _ = (300*(H+2)*A^2)*U := by ring
    _ < (factor H*A^2)*U := by
      have x : 300*(H+2)<factor H := by unfold factor;omega
      have p : 0 < A := by omega
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right x (by positivity)) (by omega)
    _ ≤ U*U := mul_le_mul_of_nonneg_right k (by omega)
    _ ≤ _ := by rw [←sq];exact v

theorem Big.small (b : Big H A U V) : H*(2*U)^3 < V^2 := by
  obtain ⟨h,a,u,_,k,v⟩ := b
  have p : 0<A := by omega
  have q : 0<U := by omega
  have t : 288*H*A^2 < U := by
    have x : 288*H < factor H := by unfold factor;omega
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right x (by positivity)) k
  apply lt_of_mul_lt_mul_right _ q.le
  calc
    _ = 8*H*(U^2)^2 := by ring
    _ ≤ 8*H*(6*A*V)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) v _) (by positivity)
    _ = V^2*(288*H*A^2) := by ring
    _ < V^2*U := by
      have r : V≠0 := by intro e; rw [e] at v;nlinarith
      exact mul_lt_mul_of_pos_left t (sq_pos_of_ne_zero r)

#print axioms get_big
#print axioms Big.defect
#print axioms Big.gap
#print axioms Big.small

end ThreeCubesResearch.FX.Rec

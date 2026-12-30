import Dec30AxesBoth

/-! The absence of very short lattice vectors persists at mixed powers. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {K C x y z : ℤ} {X : ℕ}

theorem late (f : Fixed n D A E T) (w : Twin D A E p ℓ) (u : Frozen b D A T)
    (pb : 0< b) (k : 0≤ K) :
    ∃ N : ℕ, ∀ X : ℕ, N≤ X → Smooth p ℓ X →
      Contact n D A (atPower T E b X) (X^(depth b)) ∧
      Unavailable b A (atPower T E b X) E X K := by
  obtain ⟨L,j⟩ := Axes.tangent f w u
  obtain ⟨H,i⟩ := Axes.exclusion f w u pb K k
  refine ⟨L+H+1,fun X a s => ?_⟩
  have xp : 0< X := by omega
  have d := (pow_one X).symm.le.trans (pow_le_pow_right₀ xp (scale_eqs pb).1)
  have c := j _ (by omega) (s.pow (depth b))
  exact ⟨c,i _ (by omega) s (multipleAt E _) (by unfold multipleAt;positivity)
    (dvd_mul_left _ _) c⟩

theorem tiny (pb : 0< b) (e : 0< E) (xp : 0< X)
    (f : Unavailable b A W E X K) (t : Enough E K C)
    (nz : x≠0 ∨ y≠0) (h : Mark A W (X^(depth b)) x y z)
    (l : |x|≤ C*(X:ℤ)^(m b)) (r : |y|≤ C*(X:ℤ)^(m b)) : False := by
  have a : 0<(X:ℤ) := by positivity
  have v : 0<(E:ℤ) := by positivity
  have ep : 3≤ K := t.lo
  have pm : 0< m b := by have := scales pb;omega
  rcases split_step (by positivity : 0<(X:ℤ)^(depth b))
    (by positivity : 0<(X:ℤ)^(2*m b)) v ((X:ℤ)^(m b)) z with u|u
  · obtain ⟨G,k,g,o,d,s⟩ := u
    have zt : (E:ℤ)*C≤ K :=
      (mul_le_mul_of_nonneg_right (by omega : (E:ℤ)≤1+2*(E:ℤ))
        (by have := t.c;omega : 0≤ C)).trans t.high
    refine f nz h (u:=m b+m b) (d:=0) (g:=1) (by unfold depth;omega)
      (by unfold depth;nlinarith) (Nat.coprime_one_right _) (by simp) (by simp) g d
      (times_scale a o l g.le zt) (times_scale a o r g.le zt) ?_
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (show 1≤ K by omega))
    apply le_of_mul_le_mul_left _ (pow_pos a (2*m b))
    rwa [←pow_add,show 2*m b+(m b+m b)=depth b by unfold depth;omega]
  obtain ⟨j,k,lo,hi,d,s⟩ := u
  obtain ⟨low,high⟩ := step_height a v lo hi
  have gp := (pow_pos a _).trans_le low
  have rp := (pow_pos a _).trans_le lo
  have cast : (↑(1+E*j.toNat:ℕ):ℤ)=1+E*j := by push_cast;rw [Int.toNat_of_nonneg rp.le]
  have gl : X^(2*m b)≤1+E*j.toNat := by rw [←cast] at low;exact_mod_cast low
  refine f nz h (u:=2*m b+m b) (by unfold depth;omega) (by unfold depth;nlinarith)
    (step_coprime _ _) gl (dvd_of_eq cast) gp d (times_scale a high l gp.le t.high)
    (times_scale a high r gp.le t.high) ?_
  apply (cancel_scale (a:=m b) (b:=2*m b+m b) a _).trans
    (mul_le_mul_of_nonneg_right ep (by positivity))
  rwa [show m b+(2*m b+m b)=depth b by unfold depth;omega]

#print axioms late
#print axioms tiny

end ThreeCubesResearch.Axes

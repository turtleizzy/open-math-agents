import Dec30AxesHorizontal

/-! Use a single auxiliary integer for the width bound and both interpolation congruences. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {X Y P : ℕ} {d : Sample}

theorem fixed_den (f : Fixed n D A E T) (w : Twin D A E p ℓ) (l : Frozen b D A T)
    (pb : 0< b) (U : ℕ) :
    ∃ P : ℕ, U< P ∧ ∀ X : ℕ, P< X → Smooth p ℓ X →
      Den A (atPower T E b X) (X^(depth b)) P := by
  obtain ⟨N,k⟩ := no_tiny f w l pb (le_refl 1)
  let h := U+N+1
  let e := h*depth b
  have dep := (scale_eqs pb).1
  have hp := w.left.prime
  have hq := w.right.prime
  have pp := hp.pos
  have pq := hq.pos
  have big (r : ℕ) (v : r.Prime) : h< r^h :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left v.two_le _)
  let P := p^e*ℓ^e
  have a : U< P := by
    have xe : h≤ e := Nat.le_mul_of_pos_right _ dep
    exact (show U≤ h by unfold h;omega).trans_lt (((big p hp).trans_le
      (pow_le_pow_right₀ pp xe)).trans_le (Nat.le_mul_of_pos_right _ (pow_pos pq e)))
  refine ⟨P,a,fun X y s => ?_⟩
  have xp : 0< X := by omega
  have e1 (r : ℕ) (v : r.Prime) (t : Smooth p ℓ (r^h)) (d : r^e∣X^(depth b)) :
      ¬(↑(r^e:ℕ):ℤ)∣slope A (atPower T E b X) 1 := by
    have z := big _ v
    have k1 := k _ (by unfold h at z ⊢;omega : N≤ r^h) t 0 1 (Or.inr one_ne_zero)
    have rp : 0< r^h := by omega
    rw [show r^e=(r^h)^(depth b) from pow_mul ..] at d ⊢
    exact vertical f xp rp ((Nat.pow_dvd_pow_iff dep.ne').mp d)
      (k1 (by simp) (by simpa only [abs_one,one_mul] using
        (one_le_pow₀ (n:=m b) (show (1:ℤ)≤↑(r^h:ℕ) by omega))))
  have u := e1 _ hp ⟨h,0,by simp⟩
  have v := e1 _ hq ⟨0,h,by simp⟩
  have top := s.pow (depth b)
  have r := y.trans_le (Nat.le_self_pow dep.ne' X)
  refine ⟨common_ref w top u v,?_⟩
  rcases side_of_large pp pq top r with z|z
  · exact avoid_div z (dvd_mul_right _ _) (u z)
  · exact avoid_div z (dvd_mul_left _ _) (v z)

theorem uniform {C v : ℤ} (h : (B:ℤ)∣C-v*slope A W 1) (q : Tag A W B d) :
    Along (B:ℤ) (v*slope A W 2) (coeff A 0*v*W 0^2) (scaled C d) := by
  obtain ⟨u,f⟩ := h
  obtain ⟨a,g⟩ := q.lat
  obtain ⟨z,⟨t,⟨j,i⟩,_,⟨c,o⟩⟩,⟨e,k⟩⟩ := q.lift
  constructor
  · refine ⟨u*d.y-v*a,?_⟩
    dsimp [Ladder.scaled]
    linear_combination d.y*f-v*g
  · refine ⟨C*(e+d.g*c)+d.g*(W 0^2)*(t*u-v*j),?_⟩
    dsimp [Ladder.scaled]
    linear_combination C*(k+d.g*o)+d.g*(W 0^2)*(t*f-v*i)

#print axioms fixed_den
#print axioms uniform

end ThreeCubesResearch.Axes

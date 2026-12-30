import Dec30AxesRun

/-! The samples at a good site meet the same height and mark conditions as the prime-power samples. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {P X : ℕ} {x y K : ℤ}

theorem sample (pb : 0< b) (ep : 0< E) (xp : 0< X) (e : Excellent A T E b X)
    (h : Den A (atPower T E b X) (X^(depth b)) P)
    (c : Contact n D A (atPower T E b X) (X^(depth b)))
    (u : Unavailable b A (atPower T E b X) E X K)
    (t : Enough E K (Ladder.width (order b) P))
    (a : IsCoprime x y) (l : Plane A T E b X x y)
    (r : |x|≤ Ladder.width (order b) P*(X:ℤ)^(side b))
    (s : |y|≤ Ladder.width (order b) P*(X:ℤ)^(side b)) :
    ∃ d : Sample, d.x=x ∧ d.y=y ∧ Recorded A (atPower T E b X) E P b X d := by
  have v := h.avoid x y a l
  have nz : x≠0 := fun f => v (by rw [f];exact dvd_zero _)
  obtain ⟨z,mk⟩ := Switch.mark c (by positivity) l
  obtain ⟨G,k,g,v1,v2,eq⟩ := stamp pb u t ep xp (Or.inl nz) mk r s
  let d : Sample := ⟨x,y,G,k⟩
  refine ⟨d,rfl,rfl,⟨l,z,mk,?_⟩,v,a,?_,max_le r s,g,v1,v2⟩
  · rw [Nat.cast_pow]
    exact eq
  have q := (e.gap l (Or.inl nz)).le
  have w : (X:ℤ)^(short b)≤ height d := q
  have j := scales pb
  rw [show depth b=short b+side b by unfold depth short side;omega,pow_add]
  exact mul_le_mul_of_nonneg_right (w.trans (by have := height_nn d;omega)) (by positivity)

theorem samples (w : Twin D A E p ℓ) (pb : 0< b) (xp : 0< X)
    (ep : 0< E) (s : Smooth p ℓ X) (u : 4*(p*ℓ)≤ P) (e : Excellent A T E b X)
    (h : Den A (atPower T E b X) (X^(depth b)) P)
    (c : Contact n D A (atPower T E b X) (X^(depth b)))
    (z : Unavailable b A (atPower T E b X) E X K)
    (t : Enough E K (Ladder.width (order b) P)) :
    ∃ f : Slots (order b) → Sample, Distinct f ∧ ∀ i, Recorded A (atPower T E b X) E P b X (f i) := by
  obtain ⟨a,d,k,l,⟨F⟩⟩ := basis pb xp e
  have bp : 0< X^(depth b) := by positivity
  have hp := w.left.prime
  have hq := w.right.prime
  obtain ⟨j,o,r1,r2⟩ := select F.toBlockBasis k hp hq w.apart bp
  let x (i : Slots (order b)) := F.x+run p ℓ j i*F.u
  let y (i : Slots (order b)) := F.y+run p ℓ j i*F.v
  have ex (i : Slots (order b)) : ∃ d : Sample, d.x=x i ∧ d.y=y i ∧
      Recorded A (atPower T E b X) E P b X d :=
    sample pb ep xp e h c z t (run_area F.area w (s.pow _) r1 r2 i)
      (l _ _ (F.first.plus F.second _))
      (room_width hp.pos hq.pos pb u o i F.left F.other1)
      (room_width hp.pos hq.pos pb u o i F.right F.other2)
  choose f a1 a2 recs using ex
  have nz (i) : (f i).x≠0 := fun hh => (recs i).unit (by rw [hh];exact dvd_zero _)
  refine ⟨f,⟨?_,nz,fun i => (recs i).gp.ne'⟩,recs⟩
  intro i m v
  have xi : ((f i).x:ℚ)≠0 := by exact_mod_cast nz i
  have xm : ((f m).x:ℚ)≠0 := by exact_mod_cast nz m
  have q := (div_eq_div_iff xi xm).mp (show dir (f i)=dir (f m) from v)
  rw [a2,a2,a1,a1,mul_comm,mul_comm (↑(y m):ℚ)] at q
  apply Fin.ext
  apply run_inj (j:=j) hp.pos hq.pos bp F.area
  unfold x y at q
  exact_mod_cast q.symm

#print axioms samples

end ThreeCubesResearch.Axes

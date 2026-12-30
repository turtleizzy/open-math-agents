import Dec30LadderSample

/-! Recording the short scalar lifts of the primitive directions of a frame. -/
namespace ThreeCubesResearch.Ladder

open Stride RootBarrier Block Switch

variable {p b E X h : ℕ} {A W : Vec} {K n D : ℤ}

theorem record (hp : p.Prime) (e : X^(depth b)=p^h) (pb : 0< b)
    (ep : 0< E) (xp : 0< X) (u : Unavailable b A W E X K)
    (t : Enough E K (width (order b) p)) (c : Contact n D A W (X^(depth b)))
    (F : Frame A W p (X^(depth b)) ((X:ℤ)^(side b))) :
    ∃ f : Slots (order b) → Sample, Distinct f ∧ ∀ i, Recorded A W E p b X (f i) := by
  have bp : 0< X^(depth b) := by positivity
  have ex (i : Slots (order b)) : ∃ d : Sample,
      d.x=F.X i ∧ d.y=F.Y i ∧ Recorded A W E p b X d := by
    obtain ⟨ax,ay,sx,sy⟩ := F.bounds
    have lat := F.lattice i
    obtain ⟨z,mk⟩ := mark c bp lat
    obtain ⟨G,k,g,w,v,eq⟩ := stamp pb u t ep xp (Or.inl (F.notzero i)) mk
      (lean_width ax sx i p) (lean_width ay sy i p)
    let d : Sample := ⟨F.X i,F.Y i,G,k⟩
    refine ⟨d,rfl,rfl,⟨lat,z,mk,?_⟩,F.primitive i,F.coprime hp e i,?_,
      F.upper i rfl rfl,g,w,v⟩
    · rw [Nat.cast_pow]
      exact eq
    · rw [←Nat.cast_pow]
      exact F.lower i rfl rfl
  choose f r s z using ex
  have nz (i) : (f i).x≠0 := by rw [r];exact F.notzero i
  refine ⟨f,⟨?_,nz,fun i => (z i).gp.ne'⟩,z⟩
  intro i j eq
  have xi : ((f i).x:ℚ)≠0 := by exact_mod_cast nz i
  have xj : ((f j).x:ℚ)≠0 := by exact_mod_cast nz j
  have a := (div_eq_div_iff xi xj).mp (show dir (f i)=dir (f j) from eq)
  rw [s,s,r,r,mul_comm,mul_comm (↑(F.Y j):ℚ)] at a
  apply Fin.ext
  apply F.separate hp.pos bp
  exact_mod_cast a.symm

#print axioms record

end ThreeCubesResearch.Ladder

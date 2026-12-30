import Dec30AxesCurl

/-! A square whose inner corner is separated from both opposite sides has a tricolored triangle. -/
namespace ThreeCubesResearch.Axes

open Color Finset

abbrev Site := ℕ × ℕ

def Near (x y : Site) := x.1≤ y.1+1 ∧ y.1≤ x.1+1 ∧ x.2≤ y.2+1 ∧ y.2≤ x.2+1

theorem Near.rev {x y : Site} (h : Near x y) : Near y x :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

def InCell (i j : ℕ) (x : Site) :=
  i≤ x.1 ∧ x.1≤ i+1 ∧ j≤ x.2 ∧ x.2≤ j+1

theorem InCell.near {i j : ℕ} {x y : Site} (h : InCell i j x) (k : InCell i j y) :
    Near x y := by unfold InCell at *;unfold Near;omega

theorem triangle (f : Site → Color)
    (h : ∀ x y z, Near x y → Near x z → Near y z →
      f x=start → f y=north → f z=east → False)
    {i j : ℕ} {a b c : Site} (u : InCell i j a) (v : InCell i j b) (w : InCell i j c) :
    edge (f a) (f b)+edge (f b) (f c)=edge (f a) (f c) := by
  have get (t : Color) (k : f a=t ∨ f b=t ∨ f c=t) :
      ∃ x, InCell i j x ∧ f x=t := by
    rcases k with k|k|k
    · exact ⟨a,u,k⟩
    · exact ⟨b,v,k⟩
    · exact ⟨c,w,k⟩
  apply no_three
  intro r s t
  obtain ⟨x,hx,r⟩ := get _ r
  obtain ⟨y,hy,s⟩ := get _ s
  obtain ⟨z,hz,t⟩ := get _ t
  exact h x y z (hx.near hy) (hx.near hz) (hy.near hz) r s t

theorem square (f : Site → Color) (m : ℕ) (base : f (0,0)=start)
    (x : ∀ i, f (i,0)≠north) (y : ∀ j, f (0,j)≠east)
    (h : ∀ a b c, Near a b → Near a c → Near b c →
      f a=start → f b=north → f c=east → False)
    (far : ∀ a : Site, m≤ a.1+a.2 → f a≠start) : False := by
  let u (i j : ℕ) := edge (f (i,j)) (f (i+1,j))
  let v (i j : ℕ) := edge (f (i,j)) (f (i,j+1))
  have curl (i j) : u i j+v (i+1) j=v i j+u i (j+1) := by
    have a : InCell i j (i,j) := by simp [InCell]
    have b : InCell i j (i+1,j) := by simp [InCell]
    have c : InCell i j (i,j+1) := by simp [InCell]
    have d : InCell i j (i+1,j+1) := by simp [InCell]
    exact (triangle f h a b d).trans (triangle f h a c d).symm
  have bottom (i) : u i 0=0 := no_north (x _) (x _)
  have top (i) : u i m=0 := no_start (far _ (by dsimp;omega)) (far _ (by dsimp;omega))
  have right (j) : v m j=0 := no_start (far _ (by dsimp;omega)) (far _ (by dsimp;omega))
  have left (n : ℕ) : ∑ j ∈ range n, v 0 j = mark (f (0,n)) := by
    induction n with
    | zero => simp [base,mark]
    | succ n ih =>
      rw [sum_range_succ,ih,show v 0 n=_ from no_east (y n) (y (n+1))]
      ring
  have k := around u v curl m m
  simp only [bottom,top,right,left,sum_const_zero,add_zero] at k
  have ne := far (0,m) (by simp)
  have z := y m
  cases he : f (0,m) with
  | start => exact ne he
  | north => rw [he] at k;norm_num [mark] at k
  | east => exact z he

#print axioms square

end ThreeCubesResearch.Axes

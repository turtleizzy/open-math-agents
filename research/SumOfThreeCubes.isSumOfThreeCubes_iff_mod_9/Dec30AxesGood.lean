import Dec30AxesDirection

/-! A connected unbounded set of moduli at which the lattice has no short direction. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {X N : ℕ} {x y : ℤ}

theorem Thin.wide (t : Thin A T E b X x y) (xp : 0< X) :
    |x|≤(X:ℤ)^(2*m b) ∧ |y|≤(X:ℤ)^(2*m b) := by
  have a : (X:ℤ)^(short b)≤(X:ℤ)^(2*m b) :=
    pow_le_pow_right₀ (by omega) (Nat.sub_le ..)
  exact ⟨t.left.trans a,t.right.trans a⟩

def Large (A : Vec) (T : ℕ → Vec) (E b p ℓ N : ℕ) (s : Site) :=
  N≤ rad s ∧ Excellent A T E b (scale p ℓ s)

theorem travel (f : Fixed n D A E T) (w : Twin D A E p ℓ) (l : Frozen b D A T)
    (pb : 0< b) (N : ℕ) : ∃ M : ℕ, N≤ M ∧ Unbounded (Large A T E b p ℓ M) := by
  obtain ⟨H,r⟩ := apart f w l pb
  obtain ⟨J,t⟩ := late f w l pb (le_refl 0)
  let U := 2*((↑(p*ℓ:ℕ):ℤ)^(short b))^2*|coeff A 0|
  let L := U.natAbs+1+N+H+J
  let M := L+2
  let G := Large A T E b p ℓ M
  let F (s : Site) (x y : ℤ) := Thin A T E b (scale p ℓ s) x y
  have pick (s : Site) (a : M≤ rad s) (z : ¬G s) : ∃ x y, F s x y := by
    by_contra! h
    exact z ⟨a,h⟩
  let S (s : Site) := ∃ z : Site, z.1=0 ∧ ∃ a c x y : ℤ, F z a c ∧ F s x y ∧ a*y=c*x
  have pos (s : Site) := (Nat.zero_le _).trans_lt (above w s)
  refine ⟨M,by unfold M L;omega,component (G:=G) (S:=S) (N:=M) (by unfold M;omega) ?_ ?_ ?_⟩
  · intro s a z h
    obtain ⟨x,y,xy⟩ := pick s a z
    exact ⟨s,h,x,y,x,y,xy,xy,mul_comm ..⟩
  · rintro s a _ e ⟨z,k,u,v,x,y,uv,xy,h⟩
    have se : scale p ℓ s=p^s.1 := by simp [scale,e]
    have ze : scale p ℓ z=ℓ^z.2 := by simp [scale,k]
    have hp := (above w s)
    have hq := pos z
    unfold F at uv xy
    rw [se] at xy hp
    rw [ze] at uv hq
    obtain ⟨x1,y1⟩ := xy.wide ((Nat.zero_le _).trans_lt hp)
    obtain ⟨u1,v1⟩ := uv.wide hq
    rw [Nat.cast_pow] at x1 y1 u1 v1
    apply r s.1 z.2 (by unfold M L at a;omega) x y u v xy.nz uv.nz xy.locus uv.locus x1 y1 u1 v1
    rw [mul_comm x,mul_comm y,h]
  · rintro s q a d _ g i ⟨z,k,u,v,x,y,uv,xy,h⟩
    obtain ⟨m,j,mj⟩ := pick q d g
    have low := large_common w i (show L+2≤ rad s from a)
    have cnt := (t _ (show J≤ scale p ℓ (common s q) by unfold L at low;omega) (scale_smooth _)).1
    have jn := span w i.rev
    rw [comm q s] at jn
    have high : U<(scale p ℓ (common s q):ℤ) := by unfold L at low;omega
    have bq := direction cnt f pb (span w i) jn (pos s) (pos q) high xy mj
    exact ⟨z,k,u,v,m,j,uv,mj,trans_line h bq xy.nz⟩

#print axioms travel

end ThreeCubesResearch.Axes

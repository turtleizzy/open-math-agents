import Dec29FiniteTriple
import Dec29FiniteSquare

/-! At a small checkpoint in the plane, the three restored squares give the exact cubic. -/
namespace ThreeCubesResearch.FiniteLift

variable {n s D m : ℤ} {h u w p a b : Tri}

theorem Noncube.ne (nc : Noncube n) : n ≠ 0 := by simpa using nc 0

def Radial (m n s : ℤ) (h p : Tri) : Prop := Near m (sc s (grad p)) (sc n h)

theorem Radial.rot (r : Radial m n s h p) : Radial m n s (rot h) (rot p) := by
  exact ⟨Near.y r,Near.z r,Near.x r⟩

theorem from_two (x : m ∣ dot a (grad p)) (y : m ∣ dot b (grad p))
    (e : F p ≡ n [ZMOD m]) :
    Radial m n (dot (cross a b) p) (cross a b) p := by
  obtain ⟨i,hi⟩ := x
  obtain ⟨j,hj⟩ := y
  obtain ⟨k,hk⟩ := e.symm.dvd
  unfold dot grad at hi hj
  unfold F at hk
  constructor
  all_goals apply Int.modEq_iff_dvd.mpr
  · refine ⟨-i*(cross b p).x-j*(cross p a).x-k*(cross a b).x,?_⟩
    simp only [sc,dot,grad,cross]
    linear_combination -(b.y*p.z-b.z*p.y)*hi - (p.y*a.z-p.z*a.y)*hj - (a.y*b.z-a.z*b.y)*hk
  · refine ⟨-i*(cross b p).y-j*(cross p a).y-k*(cross a b).y,?_⟩
    simp only [sc,dot,grad,cross]
    linear_combination -(b.z*p.x-b.x*p.z)*hi - (p.z*a.x-p.x*a.z)*hj - (a.z*b.x-a.x*b.z)*hk
  · refine ⟨-i*(cross b p).z-j*(cross p a).z-k*(cross a b).z,?_⟩
    simp only [sc,dot,grad,cross]
    linear_combination -(b.x*p.y-b.y*p.x)*hi - (p.x*a.y-p.y*a.x)*hj - (a.x*b.y-a.y*b.x)*hk

theorem no_zero (nc : Noncube n) (bh : Box D 1 h) (hn : Small D 1 n)
    (hh : h ≠ O) (r : Radial (D^512) n s h p) : s≠0 := by
  intro e
  subst s
  apply hh
  have j {a b : ℤ} (ha : Small D 1 a) (h0 : 0*b ≡ n*a [ZMOD D^512]) : a=0 := by
    have hl : n*a ≡ 0 [ZMOD D^512] := by simpa using h0.symm
    exact (mul_eq_zero.mp ((hn.mul ha).lift (by decide) hl)).resolve_left nc.ne
  exact Tri.ext (j bh.x (Near.x r)) (j bh.y (Near.y r)) (j bh.z (Near.z r))

theorem plane (nc : Noncube n) (e : Scene D n u w p)
    (bh : Box D 1 h) (hh : h ≠ O) (uw : dot h w=dot h u)
    (up : dot h p=dot h u) (r : Radial (D^512) n (dot h p) h p) : F w=n := by
  let s := dot h u
  rw [up] at r
  have ne := no_zero nc bh e.target hh r
  have bs : Small D 4 s := bh.dot e.start
  have x := one_sq nc ne e.target bs bh.x bh.y bh.z e.short.x e.near.x up (Near.x r) (Near.y r) (Near.z r)
  have y := one_sq nc ne e.target bs bh.y bh.z bh.x e.short.y e.near.y
    ((rot_dot h p).trans up) (Near.y r) (Near.z r) (Near.x r)
  have z := one_sq nc ne e.target bs bh.z bh.x bh.y e.short.z e.near.z
    ((rot_dot (rot h) (rot p)).trans ((rot_dot h p).trans up)) (Near.z r) (Near.x r) (Near.y r)
  change dot h w=s at uw
  apply mul_left_cancel₀ ne
  change s*F w=s*n
  unfold F
  unfold dot at uw
  linear_combination w.x*x + w.y*y + w.z*z + n*uw

#print axioms plane
#print axioms from_two

end ThreeCubesResearch.FiniteLift

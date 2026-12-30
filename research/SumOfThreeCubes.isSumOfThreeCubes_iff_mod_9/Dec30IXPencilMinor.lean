import Dec30IXSpanCut

/-! Cubic divisibility of the evaluation determinants of three conics. -/
namespace ThreeCubesResearch.IX.Pencil

open ThreeCubesResearch.IX.Span

structure Conic where
  a : Q
  d : L

def Conic.eval (p : Conic) (x y : ℤ) : L := ⟨p.a.val x y,p.d.val x y⟩

def Conic.on (p : Conic) (w : Q) := graph p.a p.d w

def mix (i j k : ℤ) (p q r : Conic) : Conic :=
  ⟨⟨i*p.a.x+j*q.a.x+k*r.a.x,i*p.a.y+j*q.a.y+k*r.a.y,i*p.a.z+j*q.a.z+k*r.a.z⟩,
   ⟨i*p.d.x+j*q.d.x+k*r.d.x,i*p.d.y+j*q.d.y+k*r.d.y⟩⟩

theorem mix_eval (i j k : ℤ) (p q r : Conic) (x y : ℤ) :
    (mix i j k p q r).eval x y =
      ⟨i*(p.eval x y).x+j*(q.eval x y).x+k*(r.eval x y).x,
       i*(p.eval x y).y+j*(q.eval x y).y+k*(r.eval x y).y⟩ := by
  apply L.ext' <;> simp only [mix, Conic.eval, Q.val, L.val] <;> ring

theorem mix_on (i j k : ℤ) (p q r : Conic) (w : Q) :
    (mix i j k p q r).on w = i*p.on w+j*q.on w+k*r.on w := by
  simp only [mix,Conic.on,graph,Q.val,L.val]
  ring

structure Sample (B s U V : ℤ) (v : L) : Prop where
  ydvd : B ∣ v.y
  xdvd : B^2 ∣ v.x - s*v.y
  xsize : |v.x| ≤ U
  ysize : |v.y| ≤ V

theorem minor {B s U V : ℤ} {v w : L}
    (hv : Sample B s U V v) (hw : Sample B s U V w) :
    ∃ k : ℤ, v.det w = B^3*k ∧ |B^3*k| ≤ 2*U*V := by
  have h : B^3 ∣ v.det w := by
    rw [pow_succ, show v.det w = (v.x-s*v.y)*w.y - (w.x-s*w.y)*v.y by
      unfold L.det
      ring]
    exact dvd_sub (mul_dvd_mul hv.xdvd hw.ydvd) (mul_dvd_mul hw.xdvd hv.ydvd)
  obtain ⟨k,hk⟩ := h
  refine ⟨k,hk,?_⟩
  rw [← hk, L.det]
  have hU : 0 ≤ U := (abs_nonneg _).trans hv.xsize
  have hV : 0 ≤ V := (abs_nonneg _).trans hv.ysize
  calc
    _ ≤ |v.x*w.y| + |v.y*w.x| := abs_sub _ _
    _ ≤ U*V + V*U := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hv.xsize hw.ysize (abs_nonneg _) hU)
        (mul_le_mul hv.ysize hw.xsize (abs_nonneg _) hV)
    _ = _ := by ring

theorem eliminate {B i j k : ℤ} {v w z : L} (hb : B ≠ 0)
    (hi : w.det z = B^3*i) (hj : z.det v = B^3*j) (hk : v.det w = B^3*k) :
    i*v.x + j*w.x + k*z.x = 0 ∧ i*v.y + j*w.y + k*z.y = 0 := by
  simp only [L.det] at hi hj hk
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 3 hb)
    linear_combination -v.x*hi-w.x*hj-z.x*hk
  · apply mul_left_cancel₀ (pow_ne_zero 3 hb)
    linear_combination -v.y*hi-w.y*hj-z.y*hk

theorem triple {B s U V x y : ℤ} {p q r : Conic} (hb : B ≠ 0)
    (hp : Sample B s U V (p.eval x y)) (hq : Sample B s U V (q.eval x y))
    (hr : Sample B s U V (r.eval x y)) (hn : (p.eval x y).det (q.eval x y) ≠ 0) :
    ∃ i j k : ℤ, k ≠ 0 ∧ |B^3*i| ≤ 2*U*V ∧ |B^3*j| ≤ 2*U*V ∧ |B^3*k| ≤ 2*U*V ∧
      (mix i j k p q r).eval x y = ⟨0,0⟩ := by
  obtain ⟨i,hi,h1⟩ := minor hq hr
  obtain ⟨j,hj,h2⟩ := minor hr hp
  obtain ⟨k,hk,h3⟩ := minor hp hq
  obtain ⟨ha,hd⟩ := eliminate hb hi hj hk
  refine ⟨i,j,k,fun h => hn (by rw [hk,h,mul_zero]),h1,h2,h3,?_⟩
  rw [mix_eval,ha,hd]

#print axioms mix_eval
#print axioms mix_on
#print axioms minor
#print axioms eliminate
#print axioms triple

end ThreeCubesResearch.IX.Pencil

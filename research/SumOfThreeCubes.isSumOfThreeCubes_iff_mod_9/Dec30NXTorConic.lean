import Dec30NXTorJump

/-! The sections d/c = u/v have a Pell equation in two integral coordinates. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {n a b c d u v : ℤ}

def ell (u v : ℤ) := v^3-4*u^3
def X (n u v c : ℤ) := ell u v*c-v^3*n
def Y (v a b : ℤ) := v*(a-b)

theorem ell_ne (u v : ℤ) (hu : u<0) (hv : 0<v) : 0 < ell u v := by
  unfold ell
  have x := pow_pos (show 0< -u by omega) 3
  linarith only [x,pow_pos hv 3]

theorem norm (u v : ℤ) (h : a+b+c=n) :
    X n u v c^2-discr u v*Y v a b^2 =
      4*v^3*u^3*n^2 + 4*ell u v*(v^3*a*b-u^3*c^2) := by
  rw [←h]
  unfold X Y discr ell
  ring

theorem Row.norm (p : Row n a b c d) (hd : d≠0) (hr : v*d=u*c) :
    X n u v c^2-discr u v*Y v a b^2=4*v^3*u^3*n^2 := by
  have e : v^3*a*b-u^3*c^2=0 := by
    apply mul_right_cancel₀ (p.nz hd).2.2
    linear_combination v^3*p.cube+((v*d)^2+v*d*(u*c)+(u*c)^2)*hr
  rw [Toric.norm u v p.level,e,mul_zero,add_zero]

theorem reverse (hv : v≠0) (hl : ell u v≠0) (hr : v*d=u*c)
    (h : a+b+c=n) (eq : X n u v c^2-discr u v*Y v a b^2=4*v^3*u^3*n^2) :
    Row n a b c d := by
  rw [norm u v h,add_eq_left] at eq
  have e := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left
    (mul_ne_zero (by decide) hl))
  refine ⟨h,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 hv)
  linear_combination c*e-((v*d)^2+v*d*(u*c)+(u*c)^2)*hr

theorem nonzero_Y (p : Row n a b c d) (hd : d≠0)
    (hu : u<0) (hv : 0<v) (hn : n≠0) (hr : v*d=u*c) :
    Y v a b≠0 := by
  have e := p.norm hd hr
  intro z
  rw [z] at e
  have nu : 0< -u := by omega
  have lt : 0<4*v^3*(-u)^3*n^2 := by positivity
  linarith only [e,lt,sq_nonneg (X n u v c)]

#print axioms Row.norm
#print axioms reverse
#print axioms nonzero_Y
end Toric

end ThreeCubesResearch.NX

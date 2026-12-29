import Dec29OrbitLine

/-! A uniform bound on a linear projection in terms of the first norm. -/
namespace ThreeCubesResearch.FOrbit

namespace Line

private theorem coeff_bound (p q : ℤ) :
    3*p^2≤4*(p^2-p*q+q^2) := by
  linarith only [sq_nonneg (p-2*q)]

private theorem each {p q x r u : ℤ} (hp : p^2≤x^2)
    (e : x^2-x*q+q^2=u^2*r) (_l : 0≤u) (j : 0≤r)
    {k : ℤ} (w : 3*k^2≤4*(u*r)) :
    (3*p*k)^2≤16*(u^3*r^2) := by
  have h : 3*p^2≤4*(u^2*r) := by
    linarith only [hp,e,coeff_bound x q]
  calc
    _ = 3*p^2*(3*k^2) := by ring
    _ ≤ 4*(u^2*r)*(4*(u*r)) := mul_le_mul h w (by positivity) (by positivity)
    _ = _ := by ring

private theorem quad {s b c x y z : ℤ} (ns : s≠0) (e : s*(b+c-x)=y-z) :
    c^2≤4*(b^2+x^2+y^2+z^2) := by
  have h : (b+c-x)^2≤(y-z)^2 := by
    rw [←e,mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (by
      have := sq_pos_of_ne_zero ns
      omega)
  linarith only [h,sq_nonneg (b+x),sq_nonneg (y+z),sq_nonneg (b+c-x+b-x)]

theorem plane_bound {s u r d f P Y D m g h : ℤ} (ns : s≠0)
    (lu : 0<u) (lr : 0≤r) (nd : d≠0) (fd : d=m*D)
    (dn : d^2-d*f+f^2=u^2*r)
    (hn : h^2-h*g+g^2=u*r) (pn : P^2-P*Y+Y^2=u^3)
    (pl : s*(u^2+r*(h+g)-3*m*g)=3*(D*h-P)) :
    (h+g)^2≤180*u^3 := by
  have nz := mul_ne_zero_iff.mp (fd ▸ nd : m*D≠0)
  have up : 1≤u := lu
  rcases lt_or_ge r u with l|l
  · have l1 : u*r≤u^2 := by rw [sq];exact mul_le_mul_of_nonneg_left l.le lu.le
    have l2 : u^2≤u^3 := by
      rw [pow_succ u 2]
      exact le_mul_of_one_le_right (sq_nonneg _) up
    linarith only [sq_nonneg (h-g),hn,l1,l2,sq_nonneg u]
  have lr1 : 1≤r := up.trans l
  have r1 : 1≤r^2 := one_le_pow₀ lr1
  have hi : 3*h^2≤4*(u*r) := by rw [←hn];exact coeff_bound h g
  have gi : 3*g^2≤4*(u*r) := by linarith only [hn,coeff_bound g h]
  have dm : m^2≤d^2 := by
    rw [fd,mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) (by have := sq_pos_of_ne_zero nz.2; omega)
  have dD : D^2≤d^2 := by
    rw [fd,mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (by have := sq_pos_of_ne_zero nz.1; omega)
  have pi : (3*P)^2≤12*(u^3*r^2) := by
    have l2 : u^3≤u^3*r^2 := le_mul_of_one_le_right (by positivity) r1
    linarith only [pn,l2,coeff_bound P Y]
  have ui : (u^2)^2≤u^3*r^2 := by
    have l1 : u≤r^2 := l.trans (by rw [sq];exact le_mul_of_one_le_right lr lr1)
    calc
      _ = u^3*u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left l1 (by positivity)
  have q := quad (s:=s) (b:=u^2) (c:=r*(h+g)) (x:=3*m*g) (y:=3*D*h)
    (z:=3*P) ns (by linear_combination pl)
  apply le_of_mul_le_mul_left _ (show 0<r^2 by omega)
  linarith only [q,pi,ui,each dm dn lu.le lr gi,each dD dn lu.le lr hi]

#print axioms plane_bound

end Line

end ThreeCubesResearch.FOrbit

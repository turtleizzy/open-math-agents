import Dec29FiniteCubic
import Dec29FiniteTriple

/-! Recover the short triple when the high precision changes lie on one line. -/
namespace ThreeCubesResearch.FiniteLift

variable {u w p v : Tri} {D n : ℤ}

theorem sc_F (a : ℤ) (p : Tri) : F (sc a p) = a^3*F p := by
  unfold sc F
  ring

theorem sc_grad (a : ℤ) (v p : Tri) : dot v (grad (sc a p)) = a^2*dot v (grad p) := by
  unfold grad sc dot
  ring

theorem expand_F (u v : Tri) (a t n : ℤ) :
    poly (F v) (a*dot u (grad v)) (a^2*dot v (grad u)) (a^3*(F u-n)) t =
    F (inc (sc a u) t v) - a^3*n := by
  unfold F poly dot grad inc sc
  ring

theorem expand_D (u v : Tri) (a t : ℤ) :
    dpoly (F v) (a*dot u (grad v)) (a^2*dot v (grad u)) t =
    dot v (grad (inc (sc a u) t v)) := by
  unfold F dpoly dot grad inc sc
  ring

def Along (v u p : Tri) := cross v (diff p u) = O

theorem Along.scale (h : Along v u p) : inc (sc v.x u) (p.x-u.x) v = sc v.x p := by
  have a := congrArg Tri.y h
  have b := congrArg Tri.z h
  simp only [cross,diff,O] at a b
  ext <;> simp only [inc,sc]
  · ring
  · linear_combination -b
  · linear_combination a

theorem Along.rot (h : Along v u p) : Along (rot v) (rot u) (rot p) :=
  congrArg ThreeCubesResearch.FiniteLift.rot (show cross v (diff p u) = O from h)

theorem line_x (e : Scene D n u w p) (sv : Box D 1 v) (ne : v.x ≠ 0)
    (a : Along v u w) (b : Along v u p) (g : D^512 ∣ dot v (grad p)) :
    F w = n := by
  have h := cubic_recover (sv.cubic.mono (by decide : 1*3+2 ≤ 9))
    ((sv.x.mul (e.start.dot sv.grad)).mono (by decide : 1+(1+1*2+2) ≤ 9))
    (((sv.x.pow 2).mul (sv.dot e.start.grad)).mono (by decide : 1*2+(1+1*2+2) ≤ 9))
    ((sv.x.pow 3).mul (e.start.cubic.sub e.target))
    (e.short.x.sub e.start.x) (e.near.x.sub (Int.ModEq.refl u.x))
  rw [expand_F,b.scale,sc_F,expand_D,b.scale,sc_grad,expand_F,a.scale,sc_F] at h
  have t := h (by rw [←mul_sub]; exact dvd_mul_of_dvd_right e.goal.symm.dvd _)
    (dvd_mul_of_dvd_right g _)
  exact mul_left_cancel₀ (pow_ne_zero 3 ne) (sub_eq_zero.mp t)

theorem rot_grad (v p : Tri) : dot (rot v) (grad (rot p)) = dot v (grad p) :=
  rot_dot v (grad p)

theorem line (e : Scene D n u w p) (sv : Box D 1 v) (ne : v ≠ O)
    (a : Along v u w) (b : Along v u p) (g : D^512 ∣ dot v (grad p)) :
    F w = n := by
  by_cases x : v.x = 0
  · by_cases y : v.y = 0
    · have z : (rot (rot v)).x ≠ 0 := by
        change v.z ≠ 0
        intro h
        exact ne (Tri.ext x y h)
      rw [←rot_F,←rot_F]
      exact line_x e.rot.rot sv.rot.rot z a.rot.rot b.rot.rot (by rwa [rot_grad,rot_grad])
    rw [←rot_F]
    exact line_x e.rot sv.rot y a.rot b.rot (by rwa [rot_grad])
  exact line_x e sv x a b g

#print axioms line

end ThreeCubesResearch.FiniteLift

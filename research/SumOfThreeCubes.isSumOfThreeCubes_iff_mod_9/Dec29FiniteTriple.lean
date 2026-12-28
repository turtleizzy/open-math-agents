import Dec29FiniteSize

/-! A triple, its cubic, its gradient divided by three and two scales of approximation. -/
namespace ThreeCubesResearch.FiniteLift

@[ext] structure Tri where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def O : Tri := ⟨0,0,0⟩

def dot (u v : Tri) : ℤ := u.x*v.x + u.y*v.y + u.z*v.z

def grad (u : Tri) : Tri := ⟨u.x^2,u.y^2,u.z^2⟩

def F (u : Tri) : ℤ := u.x^3+u.y^3+u.z^3

def cross (a b : Tri) : Tri :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩

def rot (a : Tri) : Tri := ⟨a.y,a.z,a.x⟩

def diff (a b : Tri) : Tri := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩

def sc (m : ℤ) (a : Tri) : Tri := ⟨m*a.x,m*a.y,m*a.z⟩

def inc (a : Tri) (m : ℤ) (v : Tri) : Tri :=
  ⟨a.x+m*v.x,a.y+m*v.y,a.z+m*v.z⟩

structure Near (m : ℤ) (p q : Tri) : Prop where
  x : p.x ≡ q.x [ZMOD m]
  y : p.y ≡ q.y [ZMOD m]
  z : p.z ≡ q.z [ZMOD m]

structure Box (D : ℤ) (k : ℕ) (p : Tri) : Prop where
  x : Small D k p.x
  y : Small D k p.y
  z : Small D k p.z

variable {p q r : Tri} {D m l n : ℤ} {k j : ℕ}

theorem Box.mono (h : Box D k p) (e : k ≤ j) : Box D j p :=
  ⟨h.x.mono e,h.y.mono e,h.z.mono e⟩

theorem Box.grad (h : Box D k p) : Box D (k*2) (grad p) :=
  ⟨h.x.pow 2,h.y.pow 2,h.z.pow 2⟩

theorem Box.rot (h : Box D k p) : Box D k (rot p) := ⟨h.y,h.z,h.x⟩

theorem Box.dot (h : Box D k p) (b : Box D j q) : Small D (k+j+2) (dot p q) := by
  have t := ((h.x.mul b.x).add (h.y.mul b.y)).add (h.z.mul b.z)
  exact t.mono (by omega)

theorem Box.cubic (h : Box D k p) : Small D (k*3+2) (F p) :=
  (((h.x.pow 3).add (h.y.pow 3)).add (h.z.pow 3)).mono (by omega)

theorem Box.cross (h : Box D k p) (b : Box D j q) : Box D (k+j+1) (cross p q) :=
  ⟨((h.y.mul b.z).sub (h.z.mul b.y)).mono (by omega),
    ((h.z.mul b.x).sub (h.x.mul b.z)).mono (by omega),
    ((h.x.mul b.y).sub (h.y.mul b.x)).mono (by omega)⟩

theorem Near.rot (h : Near m p q) : Near m (rot p) (rot q) := ⟨h.y,h.z,h.x⟩

theorem Near.symm (h : Near m p q) : Near m q p := ⟨h.x.symm,h.y.symm,h.z.symm⟩

theorem Near.drop (h : Near m p q) (d : l ∣ m) : Near l p q :=
  ⟨h.x.of_dvd d,h.y.of_dvd d,h.z.of_dvd d⟩

theorem Near.trans (h : Near m p q) (g : Near m q r) : Near m p r :=
  ⟨h.x.trans g.x,h.y.trans g.y,h.z.trans g.z⟩

theorem Near.grad (h : Near m p q) : Near m (grad p) (grad q) :=
  ⟨h.x.pow 2,h.y.pow 2,h.z.pow 2⟩

theorem Near.dot (h : Near m p q) (w : Tri) : dot w p ≡ dot w q [ZMOD m] :=
  ((h.x.mul_left w.x).add (h.y.mul_left w.y)).add (h.z.mul_left w.z)

theorem Near.cubic (h : Near m p q) : F p ≡ F q [ZMOD m] :=
  ((h.x.pow 3).add (h.y.pow 3)).add (h.z.pow 3)

theorem dot_grad (a : Tri) : dot a (grad a) = F a := by unfold dot grad F; ring

theorem rot_F (a : Tri) : F (rot a) = F a := by unfold rot F; ring

theorem rot_dot (a b : Tri) : dot (rot a) (rot b) = dot a b := by unfold dot rot; ring

structure Scene (D n : ℤ) (u w p : Tri) : Prop where
  target : Small D 1 n
  start : Box D 1 u
  short : Box D 72 w
  near : Near (D^128) w p
  goal : F p ≡ n [ZMOD D^512]

theorem Scene.rot (h : Scene D n p q r) : Scene D n (rot p) (rot q) (rot r) :=
  ⟨h.target,h.start.rot,h.short.rot,h.near.rot,by rw [rot_F]; exact h.goal⟩

#print axioms Scene.rot

end ThreeCubesResearch.FiniteLift

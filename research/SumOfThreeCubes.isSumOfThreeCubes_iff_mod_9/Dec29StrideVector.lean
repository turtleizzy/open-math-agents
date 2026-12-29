import Dec29StrideBits

/-! Three integer coordinates, size estimates and plane coordinates. -/
namespace ThreeCubesResearch.Stride

abbrev Vec := Fin 3 → ℤ

def cube (v : Vec) := v 0^3+v 1^3+v 2^3
def polar (a v : Vec) := a 0*v 0^2+a 1*v 1^2+a 2*v 2^2
def dot (a v : Vec) := a 0*v 0+a 1*v 1+a 2*v 2
def cross (a b : Vec) : Vec :=
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]
def det (a b v : Vec) := dot (cross a b) v

def Width (n : ℕ) (v : Vec) : Prop := ∀ i, Bits n (v i)

variable {a b v : Vec} {n m : ℕ}

theorem Width.mono (h : Width n v) (l : n ≤ m) : Width m v := fun i => (h i).mono l

theorem Width.cube (h : Width n v) : Bits (3*n+2) (cube v) :=
  ((((h 0).pow 3).add ((h 1).pow 3)).add ((h 2).pow 3)).mono (by omega)

theorem Width.dot (h : Width n a) (e : Width m b) : Bits (n+m+2) (dot a b) :=
  ((((h 0).mul (e 0)).add ((h 1).mul (e 1))).add ((h 2).mul (e 2))).mono (by omega)

theorem Width.cross (h : Width n a) (e : Width m b) : Width (n+m+1) (cross a b) := by
  intro i
  have aux (j k : Fin 3) : Bits (n+m+1) (a j*b k-a k*b j) :=
    (((h j).mul (e k)).sub ((h k).mul (e j))).mono (by omega)
  fin_cases i
  · exact aux 1 2
  · exact aux 2 0
  · exact aux 0 1

theorem Width.det (h : Width n a) (e : Width n b) (g : Width n v) :
    Bits (3*n+3) (det a b v) := ((h.cross e).dot g).mono (by omega)

theorem Width.sub (h : Width n a) (e : Width m b) : Width (max n m+1) (a-b) :=
  fun i => (h i).sub (e i)

theorem Width.smul {x : ℤ} (h : Width n a) (e : Bits m x) : Width (m+n) (x • a) :=
  fun i => e.mul (h i)

theorem cube_scale (x : ℤ) (v : Vec) : cube (x • v)=x^3*cube v := by
  simp [cube];ring

theorem polar_scale (x : ℤ) (a v : Vec) : polar a (x • v)=x^2*polar a v := by
  simp [polar];ring

theorem cross_coord (e : cross a b=0) (i j : Fin 3) : a i*b j=a j*b i := by
  have u := congrFun e 0
  have w := congrFun e 1
  have r := congrFun e 2
  simp [cross] at u w r
  fin_cases i <;> fin_cases j <;> simp <;> grind

theorem decomposition (e : det a b v=0) (i : Fin 3) :
    (cross a b i) • v = (cross v b i) • a + (cross a v i) • b := by
  simp [det,dot,cross] at e
  ext j
  fin_cases i <;> fin_cases j <;> simp [cross] <;> first | ring1 | linear_combination e

#print axioms Width.det
#print axioms cross_coord
#print axioms decomposition

end ThreeCubesResearch.Stride

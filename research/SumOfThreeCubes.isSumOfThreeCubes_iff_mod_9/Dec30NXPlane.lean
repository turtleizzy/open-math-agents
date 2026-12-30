import Dec30NXNormal

/-! The cross product is a multiple of the prescribed primitive normal exactly on one plane. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary

set_option maxHeartbeats 2000000

section
variable {R : Type*} [CommRing R]

def move (w t : R) (v x : Vec R) : Vec R :=
  ⟨x.r*v.r+(x.s+t*x.t)*v.t,(x.s+w*x.t)*v.r+w*x.r*v.s,
   (x.s+x.t)*v.s+t*x.r*v.t⟩

theorem edge_iff {w t A B C a b c x y z p : R} :
    Edge w t A B C a b c x y z p ↔
    cross ⟨A,B,C⟩ (move w t ⟨A,B,C⟩ ⟨x,y,z⟩) = sc p ⟨a,c,b⟩ := by
  constructor
  · intro h
    apply Vec.ext <;> simp only [cross,move,sc]
    · linear_combination h.f
    · linear_combination h.g
    · linear_combination h.h
  · intro h
    have h₁ := congrArg Vec.r h
    have h₂ := congrArg Vec.s h
    have h₃ := congrArg Vec.t h
    simp only [cross,move,sc] at h₁ h₂ h₃
    constructor
    · linear_combination h₁
    · linear_combination h₂
    · linear_combination h₃

theorem plane_pair {w t A B C a b c : R} (s : w+t+1=0) (u : A*a+B*c+C*b=0)
    (x : Vec R) :
    dot ⟨a,c,b⟩ (move w t ⟨A,B,C⟩ x) = dot (levelPlane w t A B C a b c) x := by
  simp only [dot,move,levelPlane]
  linear_combination -2*x.r*u+x.r*(B*c+C*b)*s

theorem normal_cross {v m u : Vec R} (h : dot u v=0) (e : dot u m=0) :
    cross u (cross v m) = ⟨0,0,0⟩ := by
  simp only [dot] at h e
  apply Vec.ext <;> simp only [cross]
  · linear_combination v.r*e-m.r*h
  · linear_combination v.s*e-m.s*h
  · linear_combination v.t*e-m.t*h

theorem primitive_cross {u p : Vec R} (z : cross u p=⟨0,0,0⟩)
    {l : Vec R} (h : dot l u=1) : p=sc (dot l p) u := by
  have h₁ := congrArg Vec.r z
  have h₂ := congrArg Vec.s z
  have h₃ := congrArg Vec.t z
  simp only [cross,dot] at h₁ h₂ h₃ h
  apply Vec.ext <;> simp only [sc,dot]
  · linear_combination l.t*h₂-l.s*h₃-p.r*h
  · linear_combination l.r*h₃-l.t*h₁-p.s*h
  · linear_combination l.s*h₁-l.r*h₂-p.t*h

end

def dual (v : Vec Eis) : Vec Eis := ⟨star v.r,star v.t,star v.s⟩
def Primitive (v : Vec Eis) := ∃ l : Vec Eis, dot l (dual v)=1
def coeff (v l : Vec Eis) (x : Vec ℤ) : Eis :=
  dot l (cross v (move W (star W) v (liftInts x)))

theorem identify {v l : Vec Eis} (h : zeroLine v) (hl : dot l (dual v)=1)
    {x : Vec ℤ} (hx : dot (normal v) x = 0) :
    Edge W (star W) v.r v.s v.t (star v.r) (star v.s) (star v.t)
      x.r x.s x.t (coeff v l x) := by
  rw [edge_iff]
  apply primitive_cross (l:=l) _ hl
  apply normal_cross
  · unfold zeroLine at h
    simp only [dot,dual]
    linear_combination h
  · have h₁ : dot (liftInts (normal v)) (liftInts x) = 0 := by
      unfold dot at hx
      simp only [dot,liftInts]
      exact_mod_cast hx
    rw [normal_cast] at h₁
    exact (plane_pair Wtrace h (liftInts x)).trans h₁

#print axioms identify

end ThreeCubesResearch.NX

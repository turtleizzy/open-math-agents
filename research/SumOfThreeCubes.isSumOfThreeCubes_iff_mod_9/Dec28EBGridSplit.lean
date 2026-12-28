import Dec28EBGridSound

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

def evalE (z : R) (e : z^2+z+1=0) : E R →+* R where
  toFun u := u.re+z*u.im
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp;ring
  map_mul' x y := by
    simp only [re_mul,im_mul]
    linear_combination -x.im*y.im*e

theorem evalE_def {z : R} (e : z^2+z+1=0) (u : E R) :
    evalE z e u=u.re+z*u.im := rfl

variable {r s : R}

theorem jointly (f : r^2+r+1=0) (g : s^2+s+1=0) (h : IsUnit (r-s))
    {a b : E R} (i : evalE r f a=evalE r f b) (j : evalE s g a=evalE s g b) :
    a=b := by
  simp only [evalE_def] at i j
  have e : a.im=b.im := by
    apply h.mul_left_cancel
    linear_combination i-j
  exact QuadraticAlgebra.ext (by linear_combination i-r*e) e

theorem interpolate (f : r^2+r+1=0) (g : s^2+s+1=0) (h : IsUnit (r-s))
    (a b : R) : ∃ x : E R, evalE r f x=a ∧ evalE s g x=b := by
  obtain ⟨w,e⟩ := h
  let u := (↑w⁻¹:R)*(a-b)
  have k : (r-s)*u=a-b := by unfold u;rw [←e,←mul_assoc,w.mul_inv,one_mul]
  exact ⟨⟨a-r*u,u⟩,by rw [evalE_def];dsimp;ring,
    by rw [evalE_def];dsimp;linear_combination -k⟩

def Norms (n : R) := ∀ x : R, IsUnit x → ∃ U : Vec R, N n U=x

theorem split_norm {n x y : R} (f : r^2+r+1=0) (g : s^2+s+1=0) (h : IsUnit (r-s))
    (j : r+s= -1) (k : r*s=1) (v : Norms n) (t : IsUnit (Q x y)) :
    ∃ B : Vec (E R), N (put n) B=⟨x,y⟩ := by
  have l : Q x y=(x+r*y)*(x+s*y) := by
    unfold Q
    linear_combination -x*y*j-y^2*k
  obtain ⟨a,b⟩ := IsUnit.mul_iff.mp (l ▸ t : IsUnit ((x+r*y)*(x+s*y)))
  obtain ⟨U,u⟩ := v _ a
  obtain ⟨V,w⟩ := v _ b
  obtain ⟨A,i₁,j₁⟩ := interpolate f g h U.r V.r
  obtain ⟨B,i₂,j₂⟩ := interpolate f g h U.s V.s
  obtain ⟨C,i₃,j₃⟩ := interpolate f g h U.t V.t
  refine ⟨⟨A,B,C⟩,jointly f g h ?_ ?_⟩
  · have d : evalE r f (put n)=n := by simp [evalE_def,put]
    simp only [N,map_sub,map_add,map_pow,map_mul,map_ofNat,d,i₁,i₂,i₃]
    exact u
  have d : evalE s g (put n)=n := by simp [evalE_def,put]
  simp only [N,map_sub,map_add,map_pow,map_mul,map_ofNat,d,j₁,j₂,j₃]
  exact w

#print axioms split_norm

end ThreeCubesResearch.FixedGrid

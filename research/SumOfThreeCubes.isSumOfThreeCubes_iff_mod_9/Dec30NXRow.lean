import Dec30NXIndex

/-! Integral unmarked rows, their defects and the direction attached to each isotropic vector. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 2000000

structure Row where
  x : ℤ
  d : Eis
  e : ℤ

def Row.defect (X : Row) := X.e-X.d.re-X.d.im
def value (X : Row) : ℤ := X.x^3+X.e*X.d.norm
def big (v : Vec Eis) := v.r.norm+kappa v
def other (v : Vec Eis) := v.r*star v.t
def step (v : Vec Eis) : Row :=
  ⟨big v,-W*star (pairProd v),-v.t.norm⟩

def merge (g t : ℤ) (X Y : Row) : Row :=
  ⟨g*X.x+t*Y.x,g*X.d+t*Y.d,g*X.e+t*Y.e⟩

def action (v : Vec Eis) (X : Row) : Vec Eis :=
  ⟨X.x*v.r+star X.d*v.t,X.d*v.r+W*X.x*v.s,X.e*v.s+star W*X.x*v.t⟩

def Link (v : Vec Eis) (X : Row) (p : Eis) :=
  cross v (action v X)=sc p (dual v)

theorem delta_step (v : Vec Eis) : (step v).defect = -gamma v := by
  simp [step,Row.defect,pairProd,gamma,W,re_star,im_star,re_mul,im_mul]
  ring

theorem delta_merge (g t : ℤ) (X Y : Row) :
    (merge g t X Y).defect = g*X.defect+t*Y.defect := by
  simp [merge,Row.defect,re_mul,im_mul]
  ring

theorem pair_aligned {v : Vec Eis} (h : zeroLine v) :
    v.t*star v.s=W*big v-star W*kappa v := by
  have q := zero_sum h
  unfold trE at q
  simp only [big,kappa,Int.cast_add]
  generalize v.t*star v.s=t at q ⊢
  apply QuadraticAlgebra.ext <;> simp [W,re_mul,im_mul]
  omega

theorem pair_aligned' {v : Vec Eis} (h : zeroLine v) :
    star v.t*v.s=star W*big v-W*kappa v := by
  have q := congrArg star (pair_aligned h)
  simp only [star_sub,star_mul,star_star,star_intCast] at q
  linear_combination q

theorem step_eigen {v : Vec Eis} (h : zeroLine v) :
    action v (step v)=sc (W*kappa v) v := by
  have s := pair_aligned h
  have t := pair_aligned' h
  have u : (big v:Eis) = v.r*star v.r+kappa v := by
    rw [big,Int.cast_add,norm_eis]
  apply Vec.ext <;> simp only [action,step,pairProd,sc,Int.cast_neg,norm_eis,
    star_mul,star_neg,star_star]
  · have e := omega_sq (w:=star W) (z:=W)
      (by rw [add_comm]; exact Wtrace) (by rw [_root_.mul_comm]; exact Wnorm)
    linear_combination -star W*v.r*s-v.r*(big v:Eis)*Wnorm+v.r*(kappa v:Eis)*e
  · linear_combination W*v.s*u
  · linear_combination -v.t*t

theorem step_link {v : Vec Eis} (h : zeroLine v) :
    Link v (step v) 0 := by
  rw [Link,step_eigen h]
  apply Vec.ext <;> simp only [sc,cross] <;> ring

theorem merge_link {v : Vec Eis} {X Y : Row} {p q : Eis}
    (h : Link v X p) (j : Link v Y q) (g t : ℤ) :
    Link v (merge g t X Y) (g*p+t*q) := by
  have a : cross v (action v (merge g t X Y)) =
      plus (sc (g:Eis) (cross v (action v X))) (sc (t:Eis) (cross v (action v Y))) := by
    apply Vec.ext <;>
      simp only [cross,action,merge,sc,plus,Int.cast_add,Int.cast_mul,star_add,
        star_mul,star_intCast] <;> ring
  unfold Link at *
  rw [a,h,j]
  apply Vec.ext <;> simp only [sc,plus] <;> ring

#print axioms delta_step
#print axioms pair_aligned
#print axioms step_eigen
#print axioms step_link
#print axioms merge_link

end ThreeCubesResearch.NX

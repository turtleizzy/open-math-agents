import Dec26GridLift

/-! Compose a difference of two cubes in the cubic order with a factor
of prescribed norm. A separate balance equation gives integer outputs. -/

namespace ThreeCubesResearch.GUMoving
open NormGrid EisensteinResidual QuadraticAlgebra

abbrev V := Vec ℤ

def sub (U W : V) : V := ⟨U.r-W.r,U.s-W.s,U.t-W.t⟩
def cube (n : ℤ) (U : V) : V := NormGrid.mul n U (NormGrid.mul n U U)

def mix (n : ℤ) (U W : V) : ℤ :=
  3*(U.r^2*W.r+n*U.s^2*W.s+n^2*U.t^2*W.t-
    n*(U.r*U.s*W.t+U.r*W.s*U.t+W.r*U.s*U.t))

def delta (n : ℤ) (U W : V) : ℤ := N n U-N n W
def X (n : ℤ) (U W : V) : ℤ := -mix n U W-delta n U W
def Y (n : ℤ) (U W : V) : ℤ := mix n W U-delta n U W

def twist : Eis := ⟨0,1⟩
def psi (U W : V) : Vec Eis :=
  ⟨pair U.r (-W.r),pair U.s (-W.s),pair U.t (-W.t)⟩

theorem sum (n : ℤ) (U W : V) :
    X n U W+Y n U W=N n (sub U W)-3*delta n U W := by
  simp only [X,Y,mix,delta,N,sub]
  ring

theorem factor (n : ℤ) (U W : V) :
    NormGrid.mul n (sub U W) (R n (psi U W))=sub (cube n U) (cube n W) := by
  apply Vec.ext <;>
    simp only [NormGrid.mul,sub,cube,R,psi,polar,pair,norm_formula] <;> ring

theorem column (n : ℤ) (U W : V) :
    N (n:Eis) (psi U W)=twist*pair (X n U W) (Y n U W) := by
  apply QuadraticAlgebra.ext <;>
    simp only [twist,psi,pair,X,Y,mix,delta,N,pow_succ,pow_zero,re_one,im_one,
      re_add,im_add,re_sub,im_sub,re_mul,im_mul,re_intCast,im_intCast,
      re_ofNat,im_ofNat,Int.cast_id] <;> ring

variable {n z : ℤ} {U W F : V}

structure Input (n z : ℤ) (U W F : V) : Prop where
  product : NormGrid.mul n F (sub (cube n U) (cube n W))=thetaSub z
  balance : (1-N n F)*N n (sub U W)=3*delta n U W

theorem Input.represented (h : Input n z U W F) :
    X n U W^3+Y n U W^3+z^3=n := by
  have point := congrArg (N n) h.product
  rw [norm_mul,norm_theta,←factor,norm_mul,norm_R,column,map_mul,
    show twist.norm=1 by rw [norm_formula];norm_num [twist],one_mul] at point
  rw [norm_formula] at point
  have hs : N n F*N n (sub U W)=X n U W+Y n U W := by
    rw [sum]
    linear_combination -h.balance
  simp only [pair] at point
  rw [←mul_assoc,hs] at point
  linear_combination point

theorem example_three : Input 3 (-5) ⟨-3,0,-1⟩ ⟨-2,-2,0⟩ ⟨1,-1,0⟩ ∧
    X 3 ⟨-3,0,-1⟩ ⟨-2,-2,0⟩=4 ∧ Y 3 ⟨-3,0,-1⟩ ⟨-2,-2,0⟩=4 := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · apply Vec.ext <;> decide +kernel
  all_goals decide +kernel

#print axioms Input.represented
end ThreeCubesResearch.GUMoving

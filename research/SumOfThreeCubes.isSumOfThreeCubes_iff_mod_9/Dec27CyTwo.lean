import Dec27CyFermat

/-! Two directions in the norm factors cannot produce a linear determinant at a unit pair sum. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

variable {n k l m e d x y z : ℤ} {A B C U V W : Vec ℤ}

def null : Vec ℤ := ⟨0,0,0⟩

theorem zero_vec (hn : ReciprocalPlane.Noncube n) (hk : k≠0)
    (h : k*N n U=0) : U=null := by
  have h0 := (mul_eq_zero.mp h).resolve_left hk
  by_cases u : U.s≠0 ∨ U.t≠0
  · exact (ReciprocalPlane.norm_ne (r:=U.r) hn u h0).elim
  push Not at u
  simp [N,u.1,u.2] at h0
  exact Vec.ext h0 u.1 u.2

theorem scalar (he : e^3=3*k*l*m) (h1 : (triple n U V W).s=0)
    (h2 : (triple n U V W).t=0) :
    (e*(triple n U V W).r)^3 = 3*(k*N n U)*(l*N n V)*(m*N n W) := by
  have h : (triple n U V W).r^3=N n U*N n V*N n W := by
    rw [←prod_norm]
    simp [N,h1,h2]
  rw [mul_pow,h,he]
  ring

theorem two_clear (hn : ReciprocalPlane.Noncube n) (h3 : Once n)
    (hd : d≠0) (hk : k≠0) (hl : l≠0) (he : e^3=3*k*l*m)
    (hx : k*N n A=d*x) (hy : l*N n B=d*y) (hz : m*N n C=d*z) (hu : ¬3∣z)
    (hf : k*N n U+l*N n V=0)
    (hs : (triple n U V C).s=0) (ht : (triple n U V C).t=0)
    (hc : 3*(polar n k A U).r+3*(polar n l B V).r=2*(e*(triple n U V C).r)) :
    U=null ∧ V=null := by
  let s := e*(triple n U V C).r
  have f : s^3= -3*(k*N n U)^2*(d*z) := by
    have h := scalar he hs ht
    rw [hz,show l*N n V= -(k*N n U) by omega] at h
    unfold s
    linear_combination h
  have g : s^3= -3*(l*N n V)^2*(d*z) := by
    rw [show l*N n V= -(k*N n U) by omega,neg_sq]
    exact f
  have s0 : s=0 := by
    refine h3.forbid (A:=polar n k A U) (B:=polar n l B V) (x:=x) (y:=y) hu ?_ ?_ hc
    · rw [polar_norm,hx]
      linear_combination x*f
    rw [polar_norm,hy]
    linear_combination y*g
  have z0 : z≠0 := by rintro rfl;exact hu (dvd_zero _)
  have u0 : k*N n U=0 := by
    rw [s0] at f
    simpa [mul_eq_zero,hd,z0] using f.symm
  exact ⟨zero_vec hn hk u0,zero_vec hn hl (by omega)⟩

#print axioms two_clear

end
end ThreeCubesResearch.CycleMatrix

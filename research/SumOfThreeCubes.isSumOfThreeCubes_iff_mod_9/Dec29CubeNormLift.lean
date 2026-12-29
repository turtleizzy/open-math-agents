import Dec29OrbitPoint

/-! A uniform cube plus Eisenstein norm at every signed level. -/
namespace ThreeCubesResearch.CubeNorm

open EisensteinResidual QuadraticAlgebra

def base (u v w k : ℤ) : ℤ := u^3+v^3-3*u^2*v+3*(u-v)*w+3*k
def face (u v w : ℤ) : Eis := ⟨u*v,w⟩
def axis (u v : ℤ) : Eis := ⟨u,u-v⟩
def pole (u v w k : ℤ) : ℤ := k*(u+v)-(face u v w).norm
def edge (u v w k : ℤ) : Eis :=
  ((pole u v w k:Eis)+(k:Eis)*axis u v)*face u v w - (⟨2*k^2,k^2⟩:Eis)

set_option maxHeartbeats 3500000 in
theorem identity (u v w k : ℤ) :
    base u v w k*k^3=pole u v w k^3+(edge u v w k).norm := by
  simp [base,edge,axis,face,norm_formula]
  simp [pole,face,norm_formula]
  ring

theorem lift (u v w : ℤ) : base u v w 1 =
    pole u v w 1^3+(edge u v w 1).norm := by
  simpa using identity u v w 1

theorem progression (v w : ℤ) :
    base (v+1) v w 1=4-3*v^2-v^3+3*w := by
  unfold base; ring

theorem solve {n v : ℤ} (c : 3∣n+v-1) :
    ∃ w, base (v+1) v w 1=n := by
  have h : (3:ℤ) ∣ v^3-v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    simp
  obtain ⟨k,hk⟩ := c
  obtain ⟨j,hj⟩ := h
  exact ⟨k+j+v^2-1, by rw [progression];linear_combination -hk-hj⟩

#print axioms identity
#print axioms solve

end ThreeCubesResearch.CubeNorm

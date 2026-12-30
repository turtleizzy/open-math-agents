import Dec30NXWCommon

/-! A primitive exact construction at infinitely many integer arguments forces polynomial cube identities. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace RigidCube

variable {A B E D : ℚ[X]}

def RationalCubes (A B E : ℚ[X]) :=
  {i : ℤ | i∈Values A ∧ i∈Values B ∧ i∈Values E}

theorem paired {i : ℤ} (r : i∈Values A) (q : i∈Values B) : i∈Values (A*B^2) := by
  obtain ⟨x,hx⟩ := r
  obtain ⟨y,hy⟩ := q
  exact ⟨x*y^2,by rw [eval_mul,eval_pow,hx,hy];ring⟩

theorem to_joint : RationalCubes A B E ⊆ Joint A B E := by
  rintro i ⟨a,b,c⟩
  exact ⟨paired a b,paired b c,paired c a⟩

theorem constant_cube {a : ℚ} {i : ℤ}
    (u : i∈RationalCubes (C a*A^3) (C a*B^3) (C a*E^3))
    (v : i∈Bezout (C a*A^3) (C a*B^3) (C a*E^3)) :
    ∃ b : ℚ, a=b^3 := by
  by_cases h : A.eval (i:ℚ)=0
  · by_cases j : B.eval (i:ℚ)=0
    · refine factor_cube u.2.2 ?_
      intro k
      obtain ⟨m,n,r,e⟩ := v
      simp [h,j,k] at e
    exact factor_cube u.2.1 j
  exact factor_cube u.1 h

theorem primitive_rigid (e : A*B*E=D^3)
    (h : (A+B+E).natDegree < max A.natDegree (max B.natDegree E.natDegree))
    (v : (RationalCubes A B E ∩ Bezout A B E).Infinite) :
    ∃ U V W : ℚ[X], A=U^3 ∧ B=V^3 ∧ E=W^3 := by
  have r := proportional e h (v.mono (fun _ z => to_joint z.1))
  obtain ⟨G,U,V,W,rfl,rfl,rfl⟩ := r
  obtain ⟨a,rfl⟩ := common_constant (v.mono Set.inter_subset_right)
  obtain ⟨i,u,j⟩ := v.nonempty
  obtain ⟨c,rfl⟩ := constant_cube u j
  exact ⟨C c*U,C c*V,C c*W,by rw [map_pow,mul_pow],
    by rw [map_pow,mul_pow],by rw [map_pow,mul_pow]⟩

def Exact (A B E : ℚ[X]) :=
  {i : ℤ | ∃ x y z : ℤ, A.eval (i:ℚ)=(x:ℚ)^3 ∧ B.eval (i:ℚ)=(y:ℚ)^3 ∧ E.eval (i:ℚ)=(z:ℚ)^3 ∧
    Toric.Primitive x y z}

theorem exact_rigid (e : A*B*E=D^3)
    (h : (A+B+E).natDegree < max A.natDegree (max B.natDegree E.natDegree))
    (v : (Exact A B E).Infinite) :
    ∃ U V W : ℚ[X], A=U^3 ∧ B=V^3 ∧ E=W^3 := by
  apply primitive_rigid e h
  refine v.mono ?_
  rintro i ⟨x,y,z,a,b,c,p⟩
  have j : i∈RationalCubes A B E := ⟨⟨x,a⟩,⟨y,b⟩,z,c⟩
  obtain ⟨l,m,n,q⟩ := p.cube
  exact ⟨j,l,m,n,by rw [a,b,c];exact_mod_cast q⟩

#print Exact
#check exact_rigid
#print axioms primitive_rigid
#print axioms exact_rigid
end RigidCube

end ThreeCubesResearch.NX

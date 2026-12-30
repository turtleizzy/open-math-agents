import Dec30NXWNormalize
import Dec30NXWPair

/-! A polynomial toric family with infinitely many matching rational cube classes is itself proportional to a triple of polynomial cubes. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace RigidCube

variable {A B C D : ℚ[X]}

theorem Pair.cubes (h : Pair A B) (e : A*B*C=D^3) (v : (Values (A*B^2)).Infinite) :
    ∃ u i j l : ℚ[X], A=u*i^3 ∧ B=u*j^3 ∧ C=u*l^3 := by
  obtain ⟨m,n,k⟩ := h
  have an : A≠0 := by intro t;rw [t,natDegree_zero] at m;omega
  have bn : B≠0 := by intro t;rw [t,natDegree_zero] at n;omega
  have h : (A*B^2).natDegree=3*A.natDegree := by
    rw [natDegree_mul an (pow_ne_zero 2 bn),natDegree_pow];omega
  have z : (A*B^2).leadingCoeff=A.leadingCoeff^3 := by
    rw [leadingCoeff_mul,leadingCoeff_pow,show B.leadingCoeff= -A.leadingCoeff by
      linear_combination k]
    ring
  obtain ⟨x,t⟩ := rigidity m (leadingCoeff_ne_zero.mpr an) h z v
  have xn : x≠0 := by
    intro i
    rw [i,zero_pow (by decide : (3:ℕ)≠0)] at t
    exact mul_ne_zero an (pow_ne_zero 2 bn) t
  have q : (B*D)^3=x^3*(C*B^2) := by
    rw [mul_pow,←e,←t]
    ring
  have dv : x ∣ B*D :=
    (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp ⟨_,q⟩
  obtain ⟨y,r⟩ := dv
  have yv : C*B^2=y^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 xn)
    rw [←q,r,mul_pow]
  exact relative bn t yv

def Joint (A B C : ℚ[X]) :=
  {i : ℤ | i∈Values (A*B^2) ∧ i∈Values (B*C^2) ∧ i∈Values (C*A^2)}

theorem proportional (e : A*B*C=D^3)
    (h : (A+B+C).natDegree < max A.natDegree (max B.natDegree C.natDegree))
    (v : (Joint A B C).Infinite) :
    ∃ u i j l : ℚ[X], A=u*i^3 ∧ B=u*j^3 ∧ C=u*l^3 := by
  rcases pair_top e h with ab|bc|ca
  · exact ab.cubes e (v.mono (fun _ r => r.1))
  · obtain ⟨u,i,j,k,p,q,r⟩ := bc.cubes (C:=A) (D:=D) (by linear_combination e)
      (v.mono (fun _ r => r.2.1))
    exact ⟨u,k,i,j,r,p,q⟩
  obtain ⟨u,i,j,k,p,q,r⟩ := ca.cubes (C:=B) (D:=D) (by linear_combination e)
    (v.mono (fun _ r => r.2.2))
  exact ⟨u,j,k,i,q,r,p⟩

#print axioms Pair.cubes
#print axioms proportional
end RigidCube

end ThreeCubesResearch.NX

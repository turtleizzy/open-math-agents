import Dec30NXZIff
import Dec30NXWClear

/-! Exactly two integer parameters allow any rational rescaling to exact cubes. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Cubic42
open Toric.Degree42

theorem scale_pair {t : ℤ} {s y z : ℚ} (hs : s≠0)
    (h : s*(B (G t):ℚ)=y^3) (k : s*(C t (F t) (G t):ℚ)=z^3) :
    t=0 ∨ t=1 := by
  apply (iff t).mp
  let r := -(G t:ℚ)*z/y
  have e : (K t:ℚ)=r^3 := by
    unfold B at h
    unfold C at k
    unfold K X
    push_cast at h k ⊢
    by_cases hy : y=0
    · rw [hy,zero_pow (by decide : (3:ℕ)≠0)] at h
      have j : (G t:ℚ)^2=0 := (mul_eq_zero.mp h).resolve_left hs
      simp [j,r,hy]
    unfold r
    rw [div_pow,eq_div_iff (pow_ne_zero 3 hy),←h,mul_pow,←k]
    ring
  obtain ⟨m,u⟩ := RigidCube.clear_root e
  refine ⟨m,?_⟩
  rw [←u] at e
  exact_mod_cast e

theorem scale_iff (t : ℤ) :
    (∃ s x y z : ℚ, s≠0 ∧ s*(A t (F t):ℚ)=x^3 ∧ s*(B (G t):ℚ)=y^3 ∧
      s*(C t (F t) (G t):ℚ)=z^3) ↔ t=0 ∨ t=1 := by
  constructor
  · rintro ⟨s,x,y,z,hs,_,h,k⟩
    exact scale_pair hs h k
  rintro (rfl|rfl)
  · exact ⟨1/81,0,9,-9,by decide +kernel⟩
  exact ⟨1/81,1,1,1,by decide +kernel⟩

#check scale_iff
#print axioms scale_pair
#print axioms scale_iff
end Cubic42

end ThreeCubesResearch.NX

import Dec30FormBuild
import Dec29FXMeshFamily
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Exact coefficient test for the signed problem, allowing a common factor and the two-cube case. -/
namespace ThreeCubesResearch.Form

open Matrix ICN.Hessian SumOfThreeCubes
set_option maxHeartbeats 900000

def Two (n : ℤ) := ∃ x y : ℤ, x^3+y^3=n
def Scaled (n : ℤ) := ∃ d m : ℤ, 0< d ∧ n=d^3*m ∧ Good m

theorem solve_iff (n : ℤ) : IsSumOfThreeCubes n ↔ Two n ∨ Scaled n := by
  constructor
  · rintro ⟨x,y,z,h⟩
    by_cases h0 : x*y*z=0
    · left
      rcases mul_eq_zero.mp h0 with hxy|hz
      · rcases mul_eq_zero.mp hxy with hx|hy
        · exact ⟨y,z,by rw [h,hx];ring⟩
        · exact ⟨x,z,by rw [h,hy];ring⟩
      exact ⟨x,y,by rw [h,hz];ring⟩
    right
    let X : Stride.Vec := ![x,y,z]
    have hx : X 0*X 1*X 2≠0 := h0
    have hn : X≠0 := by intro he;rw [he] at hx;simp at hx
    obtain ⟨d,Y,P,hd,hy,hp⟩ := MeshSharp.primitive hn
    refine ⟨d,Stride.cube Y,hd,?_,?_⟩
    · change n=Stride.cube X at h
      rw [h,hy,Stride.cube_scale]
    apply build (P:=P)
    · rw [vec3_dotProduct]
      simpa [Stride.dot,add_assoc] using hp
    · rw [hy] at hx
      intro hzero
      apply hx
      simp only [Pi.smul_apply,smul_eq_mul]
      linear_combination d^3*hzero
  rintro (⟨x,y,h⟩|⟨d,m,_,h,a,b,c,p,q,r,s,ht,hk,hs⟩)
  · exact ⟨x,y,0,by rw [← h]; ring⟩
  · obtain ⟨x,y,z,he⟩ := integral ht hk hs
    exact ⟨d*x,d*y,d*z,by rw [h,← he];ring⟩

theorem target :
    (type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9) ↔
    ∀ n : ℤ, ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) → ¬Two n → Scaled n := by
  constructor
  · intro h n hn ht
    exact ((solve_iff n).mp ((h n).mpr hn)).resolve_left ht
  · intro h n
    refine ⟨mod_9_of_isSumOfThreeCubes n,fun hn => (solve_iff n).mpr ?_⟩
    by_cases ht : Two n
    · exact Or.inl ht
    exact Or.inr (h n hn ht)

#print axioms solve_iff
#print axioms target

end ThreeCubesResearch.Form

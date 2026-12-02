import TangentForwardExample
import CubeDescentFamily
import Mathlib

/-! Exact denominators and heights on the tangent chart at (0,1,2) on X₉. -/
namespace ThreeCubesResearch.CuspNineDenominator
open TangentForwardExample CubeDescentFamily

def direction (u v : ℤ) : Vector := ![c u v,a u v,b u v]

theorem cubes (u v : ℤ) : total (direction u v)=9*(den u v)^3 := by
  change c u v ^ 3 + a u v ^ 3 + b u v ^ 3 = _
  linear_combination surface u v

theorem coprime_coordinate (u v : ℤ) (pr : IsCoprime u v)
    (good : IsCoprime (den u v) 216) : IsCoprime (den u v) (a u v) := by
  have dp : IsCoprime (den u v) v := by
    obtain ⟨m,n,h⟩ := pr.pow_left (m:=3)
    exact ⟨m,n+63*m*v^2,by unfold den;linear_combination h⟩
  obtain ⟨s,t,h⟩ := good.mul_right (dp.pow_right (n:=3))
  exact ⟨s-t,t,by unfold den a at *;linear_combination h⟩

theorem clears {u v : ℤ} (pr : IsCoprime u v) (good : IsCoprime (den u v) 216)
    (nz : den u v≠0) (h : ℤ) :
    (∀i : Fin 3,∃k : ℤ,(h:ℚ)*((direction u v i:ℚ)/((den u v:ℤ):ℚ))=k) ↔ den u v∣h := by
  have nq : ((den u v:ℤ):ℚ)≠0 := by exact_mod_cast nz
  constructor
  · intro all
    obtain ⟨k,hk⟩ := all 1
    change (h:ℚ)*(((a u v:ℤ):ℚ)/((den u v:ℤ):ℚ))=k at hk
    have eq : h*a u v=den u v*k := by
      field_simp at hk
      exact_mod_cast (show (h:ℚ)*((a u v:ℤ):ℚ)=((den u v:ℤ):ℚ)*k by linear_combination hk)
    exact (coprime_coordinate u v pr good).dvd_of_dvd_mul_right ⟨k,eq⟩
  · rintro ⟨s,rfl⟩ i
    refine ⟨s*direction u v i,?_⟩
    push_cast
    field_simp

theorem cube_scale (u v : ℤ) (hv : 0≤v) :
    216*v^3 ≤ |a u v| + |den u v| := by
  have eq : a u v-den u v=216*v^3 := by unfold a den;ring
  calc
    216*v^3 = |a u v-den u v| := by rw [eq,abs_of_nonneg (by positivity)]
    _ ≤ |a u v|+|den u v| := by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (a u v) 0 (den u v)

#print axioms cubes
#print axioms coprime_coordinate
#print axioms clears
#print axioms cube_scale
end ThreeCubesResearch.CuspNineDenominator

import Dec30QCPivScalar
import Dec26GUProduct

/-! Monicity makes the missing coordinate integral. -/
namespace ThreeCubesResearch.QC

namespace Piv

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox

variable {n k c r y z s : ℤ} {q : Eis} {A B : Vec ℤ} {E H : Vec Eis}


theorem clear (hc : c ≠ 0) (h : error n k c r z s=0) :
    ∃ y : ℤ, s=c*(y+z) ∧ form k r y z=n := by
  let m := (beta r z).norm
  have h₀ : (s-c*z)^3=3*k*c^2*m*(s-c*z)+c^3*(n-r^3-z^3+3*k*m*z) := by
    dsimp only [m]
    unfold error at h
    linear_combination h
  have h₁ : (s-c*z:ℚ)^3=3*k*c^2*m*(s-c*z)+c^3*(n-r^3-z^3+3*k*m*z) := by
    exact_mod_cast h₀
  have hq : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  obtain ⟨u,h₂⟩ := Dec26GU.rat_root (x:=((s:ℚ)-c*z)/c) (s:=3*k*m)
    (b:=n-r^3-z^3+3*k*m*z) (by push_cast; field_simp; linear_combination h₁)
  have h₃ : u*c=s-c*z := by exact_mod_cast (eq_div_iff hq).mp h₂
  have e : s=c*(u+z) := by linear_combination -h₃
  rw [e,error_eq] at h
  exact ⟨u,e,sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hc))⟩

theorem Packet.decode (h : Packet n k c q r z A B E H) :
    ∃ y : ℤ, N n A=c*(y+z) ∧ form k r y z=n := by
  have hc := h.first.1
  have hq := EisensteinResidual.norm_pos h.second.1
  have b := h.toFactors.scalar k h.second.1
  rw [h.match_eq,mul_zero] at b
  have m := h.ne
  exact clear (by omega) ((mul_eq_zero.mp b.symm).resolve_left (by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (pow_ne_zero _ hq.ne')) m))

#print axioms clear
#print axioms Packet.decode

end Piv

end ThreeCubesResearch.QC

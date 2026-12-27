import Dec27EqCut

/-! Every rational direction meets the local hypothesis. A divisible common trace also recovers the ordinary cube sum modulo nine. -/
namespace ThreeCubesResearch.EqualTests
open Matrix Dec26GCMatrix

variable {p q B A x r s e : ℤ} {a u : ℚ}

/-- Orthogonal projection of (D,H) on the line with slope p/q. -/
def offset_eq (p q r s : ℤ) (u : ℚ) : Prop :=
  ((p:ℚ)^2+3*(q:ℚ)^2)*u=p*(q*((r:ℚ)+s)-p*((s:ℚ)-r))

theorem offset_local (hc : IsCoprime p q) (h : offset_eq p q (3*r) (3*s) u) :
    ∃ v w : ℤ, ¬3∣w ∧ w*u=3*(v:ℚ) := by
  unfold offset_eq at h
  by_cases t : 3∣p
  · have qn : ¬3∣q := fun d => Int.prime_three.not_isUnit
      ((hc.of_isCoprime_of_dvd_left t).isUnit_of_dvd d)
    obtain ⟨k,rfl⟩ := t
    refine ⟨k*(q*(r+s)-3*k*(s-r)),3*k^2+q^2,?_,?_⟩
    · intro g
      exact qn (Int.prime_three.dvd_of_dvd_pow (show 3∣q^2 by omega))
    push_cast at h ⊢
    linear_combination h/3
  refine ⟨p*(q*(r+s)-p*(s-r)),p^2+3*q^2,?_,?_⟩
  · intro g
    exact t (Int.prime_three.dvd_of_dvd_pow (show 3∣p^2 by omega))
  push_cast at h ⊢
  linear_combination h

theorem form_nine (h : form r s=A*e) (he : 9∣e) : 3∣r ∧ 3∣s := by
  have d : 9∣form r s := h.symm ▸ dvd_mul_of_dvd_right he A
  unfold form at d
  have f : 3∣(r+s)^2 := by
    rw [show (r+s)^2=r^2-r*s+s^2+3*(r*s) by ring]
    omega
  obtain ⟨w,hw⟩ := Int.prime_three.dvd_of_dvd_pow f
  have hr : r= -s+3*w := by omega
  have hs : (3:ℤ)∣s^2 := by
    rw [hr,show (-s+3*w)^2-(-s+3*w)*s+s^2=3*s^2+9*(w^2-s*w) by ring] at d
    omega
  have := Int.prime_three.dvd_of_dvd_pow hs
  omega

set_option maxHeartbeats 650000 in
theorem residue (B A x r s e : ℤ) :
    9∣(coord B A x (3*r) (3*s) (9*e)).det-(x^3+(B-x)^3+(-A-B)^3) := by
  simp [coord,M,det_fin_three]
  ring_nf
  omega

#print axioms offset_local
#print axioms form_nine
#print axioms residue

end ThreeCubesResearch.EqualTests

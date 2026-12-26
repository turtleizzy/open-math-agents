import TernaryNewtonFace

/-! Algebra on the critical face in residue characteristic three.
The passage to the face from a polynomial identity is in Dec26Wild.md. -/
namespace ThreeCubesResearch.Wild

open Polynomial
local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]

theorem cube_derivative (p : R) : derivative (p^3)=0 := by
  simp only [derivative_pow,show ((3:ℕ):F)=0 by decide,map_zero,zero_mul]

/-- Removing the spacing between exponents gives a monomial
of noncubic exponent times a cube. Euler differentiation then
gives an explicit Bézout identity. -/
theorem coprime {E D H : R} {c : F} {j : ℕ} (hc : c≠0) (hj : ¬3∣j)
    (eq : E^3-E*D^2+X^j*H^3=C c) : IsCoprime D E := by
  let J := C (j : F)
  have j0 : (j : F)≠0 := mt (CharP.cast_eq_zero_iff F 3 j).mp hj
  have jp : 0<j := Nat.pos_of_ne_zero (by rintro rfl; exact hj (dvd_zero 3))
  have eu : X * derivative ((X:R)^j * H^3) = J * (X^j * H^3) := by
    rw [derivative_mul,cube_derivative,mul_zero,add_zero,derivative_pow,derivative_X]
    have xj : (X:R)^j=X*X^(j-1) := by rw [← pow_succ',Nat.sub_add_cancel jp]
    unfold J
    rw [xj]
    ring
  have ed := congrArg derivative eq
  rw [map_add,map_sub,cube_derivative,derivative_mul,derivative_C] at ed
  have bez : (X*derivative E*D-J*E*D)*D +
      (J*E^2+X*derivative (D^2))*E = J*C c := by
    linear_combination J*eq - X*ed + eu
  let r := C (((j:F)*c)⁻¹)
  have unit : r*(J*C c)=1 := by
    unfold r J
    rw [← map_mul,← map_mul,inv_mul_cancel₀ (mul_ne_zero j0 hc),map_one]
  refine ⟨r*(X*derivative E*D-J*E*D),r*(J*E^2+X*derivative (D^2)),?_⟩
  rw [mul_assoc r _ D,mul_assoc r _ E,← mul_add,bez,unit]

theorem smaller {d e s : R} {c : F} (he : e≠0) (hd : e.natDegree<d.natDegree)
    (eq : e^3-e*d^2+s^3=C c) :
    3*s.natDegree = 2*d.natDegree + e.natDegree ∧ s.natDegree < d.natDegree := by
  have d0 : d≠0 := by intro h; simp [h] at hd
  have l : (e*d^2).natDegree=e.natDegree+2*d.natDegree := by
    rw [natDegree_mul he (pow_ne_zero 2 d0),natDegree_pow]
  have r : (e^3).natDegree=3*e.natDegree := natDegree_pow _ _
  have high : (e^3).natDegree < (e*d^2).natDegree := by omega
  have small : (C c).natDegree<(e*d^2-e^3).natDegree := by
    rw [natDegree_C,natDegree_sub_eq_left_of_natDegree_lt high]
    omega
  have se : s^3=e*d^2-e^3+C c := by linear_combination eq
  have hs : 3*s.natDegree=e.natDegree+2*d.natDegree := by
    rw [← natDegree_pow, se,natDegree_add_eq_left_of_natDegree_lt small,
      natDegree_sub_eq_left_of_natDegree_lt high,l]
  omega

theorem critical_constant {d e s : R} {a b : F} (hd : d.coeff 0=0)
    (hs : s.coeff 1=0) (h : d ∣ C a - C b * derivative s * e^2) : a=0 := by
  have h0 := X_dvd_iff.mp (dvd_trans (X_dvd_iff.mpr hd) h)
  simpa [coeff_derivative,hs] using h0

theorem derivative_vanishes {d e s : R} (cop : IsCoprime d e)
    (deg : s.natDegree<d.natDegree) (h : d ∣ derivative s * e^2) :
    derivative s = 0 := by
  by_contra hn
  have first := natDegree_le_of_dvd (cop.pow_right.dvd_of_dvd_mul_right h) hn
  have last := natDegree_derivative_le s
  omega

theorem derivative_support {s : R} (hz : derivative s=0)
    {i : ℕ} (hi : s.coeff i ≠ 0) : 3∣i := by
  cases i with
  | zero => exact dvd_zero _
  | succ k =>
    have h := congrArg (fun p : R => p.coeff k) hz
    change (derivative s).coeff k = (0:R).coeff k at h
    rw [coeff_derivative,coeff_zero,← Nat.cast_succ] at h
    exact (CharP.cast_eq_zero_iff F 3 (k+1)).mp ((mul_eq_zero.mp h).resolve_left hi)

/-- The denominator b of a critical weight a/b must be divisible by nine. -/
theorem nine {E D H s : R} {c : F} {j a b : ℕ}
    (hc : c≠0) (hj : ¬3∣j) (eq : E^3-E*D^2+X^j*H^3=C c)
    (he : expand F b E≠0) (hd : (expand F b E).natDegree<(expand F b D).natDegree)
    (hface : (expand F b E)^3-expand F b E*(expand F b D)^2+s^3=C c)
    (h : expand F b D ∣ derivative s * (expand F b E)^2)
    (hs : s≠0) (lat : ∀ i, s.coeff i≠0 → ∃ k : ℤ, 3*(a:ℤ)*i=b+3*(b:ℤ)*k)
    (h3 : 3∣b) : 9∣b := by
  have hp : IsCoprime (expand F b D) (expand F b E) :=
    (coprime hc hj eq).map (expand F b).toRingHom
  have hz := derivative_vanishes hp (smaller he hd hface).2 h
  have hn : s.coeff s.natDegree≠0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hs
  obtain ⟨k,hk⟩ := lat _ hn
  obtain ⟨v,hv⟩ := derivative_support hz hn
  obtain ⟨w,hw⟩ := h3
  have z : (9:ℤ)∣(b:ℤ) := by
    refine ⟨(a:ℤ)*v-w*k,?_⟩
    rw [hv,hw] at hk
    rw [hw]
    push_cast at hk ⊢
    linear_combination -hk
  exact_mod_cast z

#print axioms coprime
#print axioms critical_constant
#print axioms nine

end ThreeCubesResearch.Wild

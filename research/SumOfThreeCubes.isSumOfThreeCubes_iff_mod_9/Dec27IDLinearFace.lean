import Dec26WildFace

/-! An Euler derivative of the weight expansion for the linear norm defect. -/
namespace ThreeCubesResearch.IDLinear
open Polynomial

local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]

theorem error_derivative {A U V E H K : R}
    (eq : H^3+U*V*A+E*A^2=K) (hk : K.natDegree=0)
    (ha : derivative A=0) (hu : derivative U=0) (hv : derivative V=0)
    (hn : A≠0) : derivative E=0 := by
  have h := congrArg derivative eq
  have hc : derivative K=0 := by rw [eq_C_of_natDegree_eq_zero hk,derivative_C]
  rw [map_add,map_add,Wild.cube_derivative] at h
  simp only [derivative_mul,ha,hu,hv,hc,
    derivative_pow,zero_mul,mul_zero,add_zero,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hn)

theorem initial_dvd {B f g : R[X]} {j : ℕ} (hb : B.coeff 0≠0)
    (eq : B*f=X^j*g) : B.coeff 0∣g.coeff 0 := by
  have nd : ¬X∣B := mt X_dvd_iff.mp hb
  obtain ⟨z,hz⟩ := prime_X.pow_dvd_of_dvd_mul_left j nd (show X^j∣B*f from ⟨g,eq⟩)
  have e : B*z=g := by
    apply mul_left_cancel₀ (pow_ne_zero j (show (X:R[X]) ≠ 0 from X_ne_zero))
    rw [←eq,hz]
    ring
  rw [←e,mul_coeff_zero]
  exact dvd_mul_right _ _

private theorem killed (p : R[X]) : derivative (p^3)=0 := by
  rw [derivative_pow,show ((3:ℕ):R)=0 from (CharP.cast_eq_zero_iff R 3 _).mpr (dvd_refl _)]
  simp

theorem linear_index {B A H J : R[X]} {k u : R} {j : ℕ}
    (h0 : B.coeff 0 ≠ 0) (hp : 0<j)
    (he : A^3-A*B^2+H^3+X^j*(C u+X*J)=C k) :
    B.coeff 0 ∣ (j:R)*u := by
  have hn : (X:R[X])^j=X*X^(j-1) := by rw [←pow_succ',Nat.sub_add_cancel hp]
  have de := congrArg derivative he
  rw [map_add,map_add,map_sub,killed,killed,derivative_C,derivative_mul,
    derivative_mul,derivative_pow,derivative_pow] at de
  have ident :
      B*(X*(derivative A*B+2*A*derivative B)) =
        X^j*(C (j:R)*(C u+X*J)+X*derivative (C u+X*J)) := by
    rw [hn] at de ⊢
    norm_num at de ⊢
    rw [show (C (2:R):R[X])=2 from map_ofNat C 2] at de
    linear_combination -X*de
  have d := initial_dvd h0 ident
  simpa only [coeff_add,coeff_C_mul,coeff_C_zero,coeff_X_mul_zero,add_zero] using d

theorem three_index {B A H J : R[X]} {k a h : R} {j : ℕ}
    (hp : 0<j) (hs : h≠0) (hc : IsCoprime (B.coeff 0) a)
    (hd : h.natDegree<(B.coeff 0).natDegree)
    (he : A^3-A*B^2+H^3+X^j*(C (a^2*h)+X*J)=C k) : 3∣j := by
  by_contra hn
  have h0 : B.coeff 0 ≠ 0 := by intro z;simp [z] at hd
  have dv := linear_index h0 hp he
  have hj : (j:F)≠0 := mt (CharP.cast_eq_zero_iff F 3 j).mp hn
  have jt : (C (j:F):R)=(j:R) := by simp
  have hu : (C ((j:F)⁻¹):R)*(j:R)=1 := by rw [←jt,←map_mul,inv_mul_cancel₀ hj,map_one]
  have da : B.coeff 0 ∣ a^2*h := by
    simpa only [←mul_assoc,hu,one_mul] using dvd_mul_of_dvd_right dv (C ((j:F)⁻¹):R)
  have dc : B.coeff 0 ∣ h := hc.pow_right.dvd_of_dvd_mul_left da
  exact hd.not_ge (natDegree_le_of_dvd dc hs)

#print axioms error_derivative
#print axioms three_index
end ThreeCubesResearch.IDLinear

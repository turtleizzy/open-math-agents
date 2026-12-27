import Dec27TransferAxis

/-! Iteration gains one power of any chosen norm divisor at each step. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {m d : ℤ} {C : Eis}

theorem pivot_unit (h : m∣C.norm) (ha : IsCoprime m (ell C)) (hd : IsCoprime m d) :
    IsCoprime m (pivot C d).norm := by
  have hr : IsCoprime m (axis C*(2*C.im-C.re)) := by
    apply cop_mod (ha.mul_right ha)
    rw [Int.modEq_iff_dvd,show axis C*(2*C.im-C.re)-ell C*ell C= -3*C.norm by
      rw [norm_formula];unfold axis ell;ring]
    exact dvd_mul_of_dvd_right h _
  apply cop_mod ((ha.mul_right hd).mul_right (hr.of_mul_right_left.pow_right (n:=2)))
  rw [pivot_norm,Int.modEq_iff_dvd,add_sub_cancel_left]
  exact dvd_mul_of_dvd_right h _

theorem pivot_precision (h : m∣C.norm) (ha : IsCoprime m (ell C)) (hd : IsCoprime m d)
    (k : ℕ) : ∃ U : Eis, IsCoprime m U.norm ∧ m^(k+1) ∣ error C d U := by
  induction k with
  | zero =>
    refine ⟨pivot C d,pivot_unit h ha hd,?_⟩
    rw [pivot_error,pow_one]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  | succ k ih =>
    obtain ⟨U,cu,hu⟩ := ih
    let T := C*star U^2
    have hn : m∣T.norm := by unfold T;rw [map_mul];exact dvd_mul_of_dvd_left h _
    have he : m^(k+1) ∣ ell T-d*U.norm := hu
    have ht : IsCoprime m (ell T) :=
      cop_mod (hd.mul_right cu) (Int.modEq_iff_dvd.mpr ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans he))
    refine ⟨U*pivot T (d*U.norm),by rw [map_mul];exact cu.mul_right (pivot_unit hn ht (hd.mul_right cu)),?_⟩
    have eq : error C d (U*pivot T (d*U.norm))=error T (d*U.norm) (pivot T (d*U.norm)) := by
      rw [error,error,map_mul,star_mul,mul_pow,mul_comm (star (pivot _ _)^2),←mul_assoc,mul_assoc d]
    rw [eq,pivot_error,show ell T^2-(d*U.norm)^2=(ell T-d*U.norm)*(ell T+d*U.norm) by ring,
      pow_succ' m (k+1),mul_assoc T.norm]
    exact mul_dvd_mul hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left he _) _)

#print axioms pivot_precision

end ThreeCubesResearch.ResidualTransfer

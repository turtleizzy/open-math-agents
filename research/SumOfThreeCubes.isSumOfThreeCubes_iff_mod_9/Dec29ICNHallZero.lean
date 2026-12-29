import Dec29ICNHallShape
import Mathlib.NumberTheory.FLT.MasonStothers
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Coprime.Lemmas

/-! A vanishing secondary gap would give an impossible radical estimate. -/
namespace ThreeCubesResearch.ICN.Hall.Barrier
open Polynomial UniqueFactorizationMonoid

private theorem const_cp (x : P) (n : ℚ) (hn : n ≠ 0) : IsCoprime x (C n) := by
  exact ⟨0,C (n⁻¹),by rw [zero_mul,zero_add,←map_mul,inv_mul_cancel₀ hn,map_one]⟩

private theorem cop8 (x : P) : IsCoprime x 8 := by
  simpa only [map_ofNat] using const_cp x 8 (by norm_num)

private theorem cop13 (x : P) : IsCoprime x 13 := by
  simpa only [map_ofNat] using const_cp x 13 (by norm_num)

private theorem cop16 (x : P) : IsCoprime x 16 := by
  simpa only [map_ofNat] using const_cp x 16 (by norm_num)

private theorem radical_bound {A c v z : P} (ha : A ≠ 0) (hc : c ≠ 0)
    (hv : v ≠ 0) (hz : z ≠ 0) (ac : IsCoprime A c)
    (big : c.natDegree < A.natDegree)
    (div : A * (c*(8*A+13*c)) ∣ (v*z)^6) :
    A.natDegree < v.natDegree+z.natDegree := by
  have h8 : (8:P)*A ≠ 0 := by simp [ha]
  have h13 : (13:P)*c ≠ 0 := by simp [hc]
  have eq := (shapes big hc).2.1
  have hn : -(8*A+13*c) ≠ 0 := by
    rw [neg_ne_zero]
    intro e
    rw [e,natDegree_zero] at eq
    omega
  have cp : IsCoprime (8*A) (13*c) :=
    ((cop8 _).symm).mul_left ((cop13 A).mul_right ac)
  have dn : ((8:P)*A).natDegree = A.natDegree := by
    rw [natDegree_mul (by norm_num) ha,natDegree_ofNat,zero_add]
  have d : 8*A*(13*c)*(-(8*A+13*c)) ∣ (v*z)^6 := by
    obtain ⟨i,j,h⟩ := (show IsCoprime (0:P) (8*13) from (cop8 _).mul_right (cop13 _))
    obtain ⟨u,hu⟩ := div
    refine ⟨-j*u,?_⟩
    linear_combination hu - A*c*(8*A+13*c)*u*h
  have r := natDegree_le_of_dvd
    (isRadical_radical 6 (v*z) (radical_dvd_self.trans d)) (mul_ne_zero hv hz)
  rw [natDegree_mul hv hz] at r
  rcases Polynomial.abc h8 h13 hn cp (by ring) with ⟨h,_,_⟩ | ⟨h,_,_⟩
  · omega
  have d0 := derivative_eq_zero.mp h
  omega

theorem no_zero {A c v w : P} (ha : A ≠ 0) (hc : c ≠ 0)
    (hv : v ≠ 0) (hw : w ≠ 0) (ac : IsCoprime A c) (vw : IsCoprime v w)
    (big : c.natDegree < A.natDegree) :
    16*A^3*w^6 ≠ c^7*v^6*(8*A+13*c)^2 := by
  intro e
  let B := 8*A+13*c
  have db : B.natDegree = A.natDegree := (shapes big hc).2.1
  have hb : B ≠ 0 := by
    intro n
    rw [n,natDegree_zero] at db
    omega
  have ab : IsCoprime A B := by
    obtain ⟨i,j,h⟩ := (cop13 A).mul_right ac
    exact ⟨i-8*j,j,by unfold B; linear_combination h⟩
  have cw : c^6 ∣ w^6 := by
    have t : IsCoprime (c^6) (16*A^3) := (cop16 _).mul_right ac.symm.pow_left.pow_right
    apply t.dvd_of_dvd_mul_left
    rw [e]
    exact ⟨c*v^6*B^2,by unfold B;ring⟩
  obtain ⟨z,hz⟩ := (pow_dvd_pow_iff_dvd (by decide : (6:ℕ) ≠ 0)).mp cw
  have nz : z ≠ 0 := right_ne_zero_of_mul (hz ▸ hw : c*z ≠ 0)
  have vz := vw.of_isCoprime_of_dvd_right (show z ∣ w from ⟨c,by rw [hz,mul_comm]⟩)
  have ident : 16*A^3*z^6 = c*B^2*v^6 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hc)
    rw [hz] at e
    unfold B
    linear_combination e
  have da : A^3 ∣ v^6 := by
    have cp : IsCoprime (A^3) (c*B^2) := ac.pow_left.mul_right ab.pow_left.pow_right
    apply cp.dvd_of_dvd_mul_left
    rw [←ident]
    exact ⟨16*z^6,by ring⟩
  have dv : v^6 ∣ A^3 := by
    apply (cop16 _).dvd_of_dvd_mul_left
    have cp : IsCoprime (v^6) (z^6) := vz.pow_left.pow_right
    apply cp.dvd_of_dvd_mul_right
    rw [ident]
    exact dvd_mul_left _ _
  have dc : c*B^2 ∣ z^6 := by
    have cp : IsCoprime (c*B^2) (16*A^3) :=
      (cop16 _).mul_right (ac.symm.mul_left ab.symm.pow_left).pow_right
    apply cp.dvd_of_dvd_mul_left
    rw [ident]
    exact dvd_mul_right _ _
  have dA : A ∣ v^6 := dvd_trans (dvd_pow_self _ (by decide : (3:ℕ) ≠ 0)) da
  have dB : c*B ∣ z^6 := dvd_trans (show c*B ∣ c*B^2 from ⟨B,by ring⟩) dc
  have d : A*(c*B) ∣ (v*z)^6 := by
    rw [mul_pow]
    exact mul_dvd_mul dA dB
  have rd := radical_bound ha hc hv nz ac big d
  have v1 := natDegree_le_of_dvd da (pow_ne_zero _ hv)
  have v2 := natDegree_le_of_dvd dv (pow_ne_zero _ ha)
  have dr := congrArg natDegree ident
  simp (disch := simp [*]) only [natDegree_mul,natDegree_pow,natDegree_ofNat] at v1 v2 dr
  omega

#print axioms no_zero
end ThreeCubesResearch.ICN.Hall.Barrier

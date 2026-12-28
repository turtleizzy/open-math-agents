import PolynomialFlexNorm

/-! The normalized constant coefficient at a divisor of a monomial minus a cube. -/
namespace ThreeCubesResearch.Pole

open Polynomial PolynomialFlexNorm

theorem norm_monomial {K : Type*} [Field K] {H V : K[X]} {a : K} {r d : ℕ}
    (nz : H ≠ 0) (degree : H.natDegree=2*d) (dvd : H ∣ C a*X^r-V^3) :
    ∃ w : K, w^3=a^(2*d)*(H.coeff 0/H.leadingCoeff)^r := by
  have root : (algebraMap K (AdjoinRoot H) a)*(AdjoinRoot.root H)^r=(AdjoinRoot.mk H V)^3 := by
    have h := AdjoinRoot.mk_eq_zero.mpr dvd
    simpa only [map_sub,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,
      AdjoinRoot.algebraMap_eq,sub_eq_zero] using h
  have en := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis nz)
  rw [AdjoinRoot.minpoly_powerBasis_gen,AdjoinRoot.powerBasis_gen,
    AdjoinRoot.powerBasis_dim,coeff_mul_C,degree,pow_mul] at en
  norm_num at en
  refine ⟨Algebra.norm K (AdjoinRoot.mk H V),?_⟩
  rw [← map_pow,← root,map_mul,map_pow,en,Algebra.norm_algebraMap,
    (AdjoinRoot.powerBasis nz).finrank,AdjoinRoot.powerBasis_dim,degree,div_eq_mul_inv]

theorem nine_obstruction {u : ℚ} {r : ℕ} (hr : ¬3 ∣ r)
    (he : u^3=(9:ℚ)^r) : False := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have val := congrArg (padicValRat 3) he
  rw [show (9:ℚ)=(3:ℚ)^2 by norm_num,padicValRat.pow,padicValRat.pow,padicValRat.pow] at val
  have self : padicValRat 3 (3:ℚ)=1 := padicValRat.self (by decide : 1<3)
  rw [self] at val
  norm_num at val
  omega

end ThreeCubesResearch.Pole

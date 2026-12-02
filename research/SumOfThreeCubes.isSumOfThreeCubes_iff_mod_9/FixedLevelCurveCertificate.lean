import FixedLevelPoleTest
import RationalSectionDensity

/-! Integral certificates for fixed-level rational parametrizations. -/
namespace ThreeCubesResearch.FixedLevelCurveCertificate
open Polynomial SectionProjectiveCharts

theorem numerator_ideal (A U : Fin 3 → ℚ[X]) (D V : ℚ[X]) (n : ℚ) (nn : n≠0)
    (lev : ∑ i,(A i)^3=C n*D^3) (red : ∑ i,U i*A i+V*D=1) :
    ∃ W : Fin 3 → ℚ[X], ∑ i,W i*A i=1 := by
  let t := V*D
  refine ⟨fun i => U i*(1+t+t^2)+C n⁻¹*V^3*(A i)^2,?_⟩
  have inv : C n⁻¹*C n=(1:ℚ[X]) := by rw [←map_mul,inv_mul_cancel₀ nn,map_one]
  simp only [Fin.sum_univ_three] at red lev ⊢
  dsimp [t]
  linear_combination (1+V*D+(V*D)^2)*red + C n⁻¹*V^3*lev + (V*D)^3*inv

theorem uniform (A : Fin 3 → ℤ[X]) (D : ℚ[X]) (n : ℚ) (nn : n≠0)
    (U : Fin 3 → ℚ[X]) (V : ℚ[X]) (d : ℕ) (j : Fin 3)
    (deg : ∀ i,(A i).natDegree≤d) (top : (A j).coeff d≠0)
    (lev : ∑ i,((A i).map (Int.castRingHom ℚ))^3=C n*D^3)
    (red : ∑ i,U i*(A i).map (Int.castRingHom ℚ)+V*D=1) :
    ∃ L : ℤ, L≠0 ∧ ∀ a b : ℤ, IsCoprime a b → ∃ W : Fin 3 → ℤ,
      ∑ i,W i*value (A i) d a b=L := by
  obtain ⟨S,hS⟩ := numerator_ideal _ U D V n nn lev red
  obtain ⟨c,Y,hc,e⟩ := ReducedSectionCertificate.clear_bezout A S hS
  let k := (Y 0).natDegree+(Y 1).natDegree+(Y 2).natDegree
  have du : ∀ i,(Y i).natDegree≤k := by intro i; fin_cases i <;> dsimp [k] <;> omega
  have nc : (c:ℤ)≠0 := by exact_mod_cast hc
  exact ⟨_,mul_ne_zero (mul_ne_zero nc (pow_ne_zero _ top)) nc,fun a b cp =>
    SectionOneChart.single_chart A Y d k c j deg du e a b cp⟩

theorem pole_degree (D : ℤ[X]) (e : ℕ) (dd : D.natDegree≤e) (b : ℤ) (nb : b≠0) :
    (RationalSectionDensity.second D e b).natDegree≤D.natDegree := by
  let Q := RationalSectionDensity.second D e b
  have eq : Q.comp (C b*X)=C (b^e)*D := Polynomial.funext (fun t => by
    simp only [eval_comp,eval_mul,eval_C,eval_X]
    rw [show b*t=t*b by ring,RationalSectionDensity.specialization]
    apply (Int.cast_injective (α:=ℚ))
    rw [SectionHomogeneousLevel.rat_value _ _ dd _ _ nb,Int.cast_mul,
      mul_div_cancel_right₀ _ (by exact_mod_cast nb : (b:ℚ)≠0)]
    rw [show ((D.map (Int.castRingHom ℚ)).eval (t:ℚ))=((D.eval t:ℤ):ℚ) from
      eval_map_apply (Int.castRingHom ℚ) t]
    push_cast
    ring)
  have h := congrArg natDegree eq
  have bd : (C b*X).natDegree=1 := by rw [natDegree_mul (C_ne_zero.mpr nb) X_ne_zero,natDegree_C,natDegree_X]
  rw [natDegree_comp,bd,mul_one] at h
  exact h.trans_le (natDegree_C_mul_le _ _)

/-- A rational curve of nonzero fixed level with a pole at infinity and a
nonconstant denominator has only finitely many integral rational parameters.
The construction enumerates the signed divisors and univariate roots. -/
theorem finite_parameters (A : Fin 3 → ℤ[X]) (D : ℤ[X]) (n : ℚ) (nn : n≠0)
    (U : Fin 3 → ℚ[X]) (V : ℚ[X]) (e k : ℕ) (j : Fin 3)
    (degree : ∀ i,(A i).natDegree≤e+(k+1)) (top : (A j).coeff (e+(k+1))≠0)
    (dd : D.natDegree≤e) (pole : D.natDegree≠0)
    (lev : ∑ i,((A i).map (Int.castRingHom ℚ))^3=C n*(D.map (Int.castRingHom ℚ))^3)
    (red : (∑ i,U i*(A i).map (Int.castRingHom ℚ))+V*(D.map (Int.castRingHom ℚ))=1) :
    ∃ T : Finset ℚ, ∀ t : ℚ, (∃ v : Fin 3 → ℤ, ∀ i,((A i).map (Int.castRingHom ℚ)).eval t=
      (D.map (Int.castRingHom ℚ)).eval t*(v i:ℚ)) → t∈T := by
  classical
  obtain ⟨L,nL,cert⟩ := uniform A _ n nn U V _ j degree top lev red
  let E := Finset.Icc (-|L|) |L|
  have inc (w : ℤ) (dw : w∣L) : w∈E := by
    apply Finset.mem_Icc.mpr
    apply abs_le.mp
    rw [←Int.natCast_natAbs,←Int.natCast_natAbs]
    exact_mod_cast Int.natAbs_le_of_dvd_ne_zero dw nL
  let Q := RationalSectionDensity.second D e
  have deg (b : ℤ) (hb : b≠0) : 0<(Q b).degree ∧ (Q b).natDegree≤D.natDegree := by
    exact ⟨natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero
      (RationalSectionDensity.nonconstant D e dd pole b hb)),pole_degree D e dd b hb⟩
  let P := fun a b i => value (A i) (e+(k+1)) a b
  obtain ⟨F,_,all⟩ := FixedLevelPoleTest.enumerate L E inc Q D.natDegree deg P cert k
  refine ⟨F.image (fun ab : ℤ × ℤ => (ab.1:ℚ)/(ab.2:ℚ)),?_⟩
  rintro t ⟨v,ev⟩
  have nz : (t.den:ℤ)≠0 := by exact_mod_cast t.den_ne_zero
  refine Finset.mem_image.mpr ⟨(t.num,t.den),all t.num t.den nz t.isCoprime_num_den ⟨v,?_⟩,?_⟩
  · intro i
    dsimp [P,Q]
    rw [RationalSectionDensity.specialization]
    apply (Int.cast_injective (α:=ℚ))
    push_cast
    rw [SectionHomogeneousLevel.rat_value _ _ (degree i) _ _ nz,
      SectionHomogeneousLevel.rat_value _ _ dd _ _ nz,Int.cast_natCast,t.num_div_den,ev,pow_add]
    ring
  · simpa only [Int.cast_natCast] using t.num_div_den

#print axioms finite_parameters
#print axioms numerator_ideal
#print axioms uniform
#print axioms pole_degree
end ThreeCubesResearch.FixedLevelCurveCertificate

import Dec28SATarget
import Dec28SAIsometry

/-! Prescribing an exact prime-power factor of the second sextic and an integral row using it. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra.Supply

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n R : ℤ} {p : ℕ}

theorem Source.chart (s : Source n p) (hr : (p:ℤ) ∣ R) (i : ℕ) (L : ℤ) :
    ∃ k C D : ℤ, ∃ U : Vec ℤ, L < k ∧ Normalized n k C D U ∧
      Atwo n k ≡ R [ZMOD (p:ℤ)^i] := by
  obtain ⟨y,q,he⟩ := s.prescribe hr i
  have f : Full.Plan n 1 := ⟨s.nz,by decide,fun _ pp d => (pp.not_dvd_one d).elim,by simp⟩
  obtain ⟨a,b,c,pa,h⟩ := Full.target_progression f q (R:=0) (fun _ _ _ => dvd_zero _) 0
  obtain ⟨j,hj⟩ := (beyond (curve_growth a b c 1) (by decide)
    (by positivity) (max L (80*(|n| +2)))).exists
  let k := a*(j:ℤ)^2+b*j+c
  have hk : max L (80*(|n| +2)) < k := by simpa [curve,k] using hj
  obtain ⟨hL,big⟩ := max_lt_iff.mp hk
  have cp : IsCoprime (k^3-n) k := by
    obtain ⟨u,v,e⟩ := (h j).cop
    exact ⟨-v,u+v*k^2,by unfold k; linear_combination e⟩
  obtain ⟨C,D,U,seed⟩ := Normalized.exists_of big (fun p hp hd => ((h j).support p hp hd).1) cp
  have hw := (h j).base
  rw [Nat.cast_pow] at hw
  exact ⟨k,C,D,U,hL,seed,(atwo_move n hw).trans he⟩

theorem Source.valuation (s : Source n p) {e : ℕ} (he : 0 < e) (a L : ℤ) :
    ∃ k C D : ℤ, ∃ U : Vec ℤ, ∃ P : Params n k C D U, L < k ∧
      ∃ w : ℤ, P.v=(p:ℤ)^e*w ∧ w ≡ a [ZMOD (p:ℤ)^e] := by
  let R := scaleTwo n ^ 3*((p:ℤ)^e*a)
  have hr : (p:ℤ) ∣ R := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _) _
  obtain ⟨k,C,D,U,hL,seed,hk⟩ := s.chart hr (e+e) L
  obtain ⟨P⟩ := seed.params
  have cp : IsCoprime (p:ℤ) (scaleTwo n) :=
    (s.support 1).two.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 1≠0))
      |>.of_isCoprime_of_dvd_right (by unfold scaleTwo; split <;> simp)
  rw [← P.parts.second] at hk
  have hz := cancel_mod ((cp.pow_left (m:=e+e)).pow_right (n:=3)) hk
  rw [pow_add] at hz
  obtain ⟨z,hz⟩ := hz.symm.dvd
  exact ⟨k,C,D,U,P,hL,a+(p:ℤ)^e*z,by linear_combination hz,
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨z,by ring⟩)⟩

theorem Source.arrange (s : Source n p) {e : ℕ} (he : 0 < e) (L : ℤ) :
    ∃ k C D : ℤ, ∃ U : Vec ℤ, ∃ P : Params n k C D U,
      L < k ∧ (p:ℤ)^e ∣ P.v ∧ ¬ (p:ℤ)^(e+1) ∣ P.v ∧
      ∃ r Y d : ℤ, ∃ V : Eis, Row n C D r Y d 1 V U ∧ IsCoprime (p:ℤ) r ∧
        (∀ j : ℤ, A n C D ∣ 3*(j*r) ↔ P.u₀*(p:ℤ)^e ∣ j) := by
  obtain ⟨k,C,D,U,P,hL,w,hw,ew⟩ := s.valuation he 1 L
  have ep := ew.of_dvd (dvd_pow_self _ he.ne')
  have cp := cop_mod (show IsCoprime (p:ℤ) 1 from ⟨0,1,by ring⟩) ep.symm
  have dp : (p:ℤ) ≠ 0 := by exact_mod_cast s.prime.ne_zero
  have nd : ¬ (p:ℤ)^(e+1) ∣ P.v := by
    rw [hw,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ dp)]
    exact (Nat.prime_iff_prime_int.mp s.prime).coprime_iff_not_dvd.mp cp
  have S : P.Choice P.u₀ 1 ((p:ℤ)^e) w := ⟨by ring,hw,⟨0,1,by ring⟩,cp.pow_left,s.support e⟩
  obtain ⟨r,hr⟩ := S.residue
  have h := hr r (Int.ModEq.refl _)
  have cr := (S.coprime h).of_mul_left_right.of_isCoprime_of_dvd_left (dvd_pow_self _ he.ne')
  have u := (P.choice_iff (r:=r)).mpr ⟨_,_,_,_,S,h⟩
  obtain ⟨hd,j,z,hj,hz⟩ := P.integral_iff.mp u
  obtain ⟨l,hl⟩ := P.third_exists hj hz
  have dv : A n C D ∣ r*B n C D r := ⟨_,P.tilt_eq hj⟩
  obtain ⟨Y,hy⟩ := base_select P.seed.data hd dv
  obtain ⟨d,hd'⟩ := factor_select P.seed.data hd dv
  exact ⟨k,C,D,U,P,hL,⟨w,hw⟩,nd,r,Y,d,P.pair j z l,
    row_of_equations P.seed.data hy (by simpa using hd') (P.pair_eq hj hz hl),
    cr,S.denominator h⟩

#print axioms Source.chart
#print axioms Source.valuation
#print axioms Source.arrange

end ThreeCubesResearch.CubicBalance.SkewAlgebra.Supply

import HBMTranslatedCompletedEnergy
import HBMTranslatedVariableLoss

/-! Recovery of the HBM 2001 (13.4) large-denominator exponents, including
the moving cutoff d₀ = V Y¹⁵ / X + V^(1/6) of HBM 2004 Lemma 4.3. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedSourceRange
open Filter HBMTranslatedCompletedEnergy HBMTranslatedDyadicEnergies

theorem cutoff {X V τ Y : ℝ} (x1 : 1≤X) (vx : X≤V) (vbound : V≤X^(3/2-τ))
    (_t0 : 0≤τ) (t1 : τ≤1/4) (y1 : 1≤Y) :
    V*Y^15/X+V^(1/6:ℝ) ≤ 2*Y^15*V^(1/3:ℝ)*X^(-(2/3)*τ) := by
  have xp : 0<X := lt_of_lt_of_le zero_lt_one x1
  have vp : 0<V := xp.trans_le vx
  have hV : V^(2/3:ℝ)≤X^(1-(2/3)*τ) := by
    apply (Real.rpow_le_rpow vp.le vbound (by norm_num : (0:ℝ)≤2/3)).trans_eq
    rw [←Real.rpow_mul xp.le];congr 1;ring
  have first : V/X ≤ V^(1/3:ℝ)*X^(-(2/3)*τ) := by
    apply (div_le_iff₀ xp).2
    calc
      V = V^(1/3:ℝ)*V^(2/3:ℝ) := by rw [←Real.rpow_add vp];norm_num
      _ ≤ V^(1/3:ℝ)*X^(1-(2/3)*τ) := by gcongr
      _ = _ := by rw [mul_assoc,show 1-(2/3)*τ= -(2/3)*τ+1 by ring,Real.rpow_add xp,Real.rpow_one]
  have step : X^((2/3)*τ) ≤ V^(1/6:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le x1 (by linarith)).trans
      (Real.rpow_le_rpow xp.le vx (by norm_num))
  have second : V^(1/6:ℝ)≤V^(1/3:ℝ)*X^(-(2/3)*τ) := by
    rw [show -(2/3:ℝ)*τ = -((2/3)*τ) by ring,Real.rpow_neg xp.le,←div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos xp _)).2
    calc
      _ ≤ V^(1/6:ℝ)*V^(1/6:ℝ) := by gcongr
      _ = _ := by rw [←Real.rpow_add vp];norm_num
  have yp : 1≤Y^15 := one_le_pow₀ y1
  have w : 0≤V^(1/3:ℝ)*X^(-(2/3)*τ) := by positivity
  have a := mul_le_mul_of_nonneg_left first (show 0≤Y^15 by positivity)
  have b := second.trans ((le_mul_of_one_le_left w yp))
  linarith only [a,b,show V*Y^15/X=Y^15*(V/X) by ring,show 2*Y^15*V^(1/3:ℝ)*X^(-(2/3)*τ)=2*(Y^15*(V^(1/3:ℝ)*X^(-(2/3)*τ))) by ring]

theorem budget {u v S : ℕ} {W r C Y : ℝ} (wp : 0≤W) (rp : 0<r) (r1 : r≤1)
    (cp : 0≤C) (y1 : 1≤Y) (side : (S:ℝ)≤C*W)
    (endpoint : (2:ℝ)^v≤2*C*W*Y^15*r^4)
    (divs : (tauMax (2^(v+1)):ℝ)≤r⁻¹) :
    largeBudget u v S ≤ C^3*W^3*(128/(Real.sqrt 2)^u+148032*Y^45*r^3) := by
  have yp : 0≤Y := zero_le_one.trans y1
  have hr : r^12≤r^4 := pow_le_pow_of_le_one rp.le r1 (by decide)
  have hy : Y^15≤Y^45 := pow_le_pow_right₀ y1 (by decide)
  have sd := pow_le_pow_left₀ (Nat.cast_nonneg S : (0:ℝ)≤S) side 2
  have term1 : (2:ℝ)^v*S^2≤2*C^3*W^3*Y^45*r^4 := by
    calc
      _ ≤ (2*C*W*Y^15*r^4)*(C*W)^2 := mul_le_mul endpoint sd (sq_nonneg _) (by positivity)
      _ = 2*C^3*W^3*Y^15*r^4 := by ring
      _ ≤ _ := by gcongr
  have term2 : ((2:ℝ)^v)^3≤8*C^3*W^3*Y^45*r^4 := by
    apply (pow_le_pow_left₀ (by positivity) endpoint 3).trans
    calc
      _ = 8*C^3*W^3*Y^45*r^12 := by ring
      _ ≤ _ := by gcongr
  have pt : 0≤(tauMax (2^(v+1)):ℝ) := Nat.cast_nonneg _
  have add : 288*(2:ℝ)^v*S^2+18432*((2:ℝ)^v)^3≤148032*C^3*W^3*Y^45*r^4 := by
    linarith only [term1,term2,show 288*(2:ℝ)^v*S^2=288*((2:ℝ)^v*S^2) by ring]
  have both := mul_le_mul divs add (by positivity) (inv_nonneg.2 rp.le)
  have fst : 128*(S:ℝ)^3/(Real.sqrt 2)^u≤128*(C*W)^3/(Real.sqrt 2)^u := by gcongr
  dsimp only [largeBudget]
  apply (add_le_add fst both).trans_eq
  field_simp [rp.ne']

theorem source_budget {u v S : ℕ} {X V τ Y C : ℝ} (x1 : 1≤X) (vx : X≤V)
    (vbound : V≤X^(3/2-τ)) (t0 : 0≤τ) (t1 : τ≤1/4) (y1 : 1≤Y) (cp : 0≤C)
    (side : (S:ℝ)≤C*V^(1/3:ℝ)) (endpoint : (2:ℝ)^v≤C*(V*Y^15/X+V^(1/6:ℝ)))
    (divs : (tauMax (2^(v+1)):ℝ)≤X^(τ/6)) :
    largeBudget u v S ≤ C^3*V*(128/(Real.sqrt 2)^u+148032*Y^45*X^(-τ/2)) := by
  have xp := zero_lt_one.trans_le x1
  have vp := xp.trans_le vx
  let r := X^(-τ/6)
  let W := V^(1/3:ℝ)
  have rp : 0<r := Real.rpow_pos_of_pos xp _
  have r1 : r≤1 := by simpa [r] using Real.rpow_le_rpow_of_exponent_le x1 (show -τ/6≤0 by linarith)
  have r4 : r^4=X^(-(2/3)*τ) := by dsimp only [r];rw [←Real.rpow_mul_natCast xp.le];congr 1;ring
  have r3 : r^3=X^(-τ/2) := by dsimp only [r];rw [←Real.rpow_mul_natCast xp.le];congr 1;ring
  have W3 : W^3=V := by dsimp only [W];rw [←Real.rpow_mul_natCast vp.le];norm_num
  have ep := endpoint.trans (mul_le_mul_of_nonneg_left (cutoff x1 vx vbound t0 t1 y1) cp)
  have ep' : (2:ℝ)^v≤2*C*W*Y^15*r^4 := by
    apply ep.trans_eq;dsimp only [W];rw [r4];ring
  have dv : (tauMax (2^(v+1)):ℝ)≤r⁻¹ := by
    dsimp only [r];rw [show -τ/6= -(τ/6) by ring,Real.rpow_neg xp.le,inv_inv];exact divs
  have hb := budget (u:=u) (W:=W) (Real.rpow_nonneg vp.le _) rp r1 cp y1 side ep' dv
  rw [W3,r3] at hb
  exact hb

theorem divisor_at_source (A : ℝ) : ∀ᶠ X : ℝ in atTop,∀ v : ℕ,
    ((2^(v+1):ℕ):ℝ)≤X^A →
    (tauMax (2^(v+1)):ℝ)≤X^((1/6:ℝ)/(Real.log (Real.log X))^(1/6:ℝ)) := by
  filter_upwards [HBMTranslatedVariableLoss.variable_bound A (by norm_num : (0:ℝ)<1/6) 1] with X h
  intro v bound
  let b := 2^(v+1)
  have positive : 0<b := pow_pos (by decide : 0<2) _
  obtain ⟨q,hq,eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 b)
    ⟨1,Finset.mem_Icc.2 ⟨le_rfl,positive⟩⟩ (fun q : ℕ => q.divisors.card)
  change (((Finset.Icc 1 b).sup _ : ℕ):ℝ)≤_
  rw [eq]
  simpa using h q (Finset.mem_Icc.1 hq).1 ((Nat.cast_le.2 (Finset.mem_Icc.1 hq).2).trans bound)

/-- The exact high-frequency energy in any translated cube satisfies the
published (13.4) saving on its actual moving source range. The coefficient
and reciprocal-modulus factors are displayed explicitly. -/
theorem high_source (A₀ : ℝ) : ∀ᶠ X : ℝ in atTop,
    let τ := 1/(Real.log (Real.log X))^(1/6:ℝ)
    ∀ {S u v c N : ℕ} [NeZero S] (_uv : u≤v) (_cp : 0<c) (_np : 0<N)
    (B : ℕ) (T : Finset HBMTranslatedFareyCluster.Row)
    (_valid : ∀ w∈T,N<w.1 ∧ w.1≤B ∧ ∀ i,w.2 i<c*w.1)
    (_region : ∀ w∈T,2^u≤(HBMTranslatedFrequencyReduction.reduce (HBMTranslatedHighDenominator.frequency c w)).1 ∧
      (HBMTranslatedFrequencyReduction.reduce (HBMTranslatedHighDenominator.frequency c w)).1<2^(v+1))
    (z : HBMTranslatedPrimitiveTriples.Vec) (U : Finset HBMTranslatedPrimitiveTriples.Vec)
    (_box : ∀ w∈U,∀ i,z i≤w i ∧ w i<z i+S) (a : HBMTranslatedPrimitiveTriples.Vec→ℂ)
    (V Y C J : ℝ) (_vx : X≤V) (_vbound : V≤X^(3/2-τ)) (_y1 : 1≤Y) (_cpos : 0≤C)
    (_side : (S:ℝ)≤C*V^(1/3:ℝ)) (_endpoint : (2:ℝ)^v≤C*(V*Y^15/X+V^(1/6:ℝ)))
    (_size : ((2^(v+1):ℕ):ℝ)≤X^A₀)
    (_factor : prefactor c N B*(1+2*Real.pi)^6*(∑ t ∈ U,‖a t‖^2)≤J*X*Y),
    energy c T U a ≤ J*C^3*X*V*(128*Y/(Real.sqrt 2)^u+148032*Y^46*X^(-τ/2)) := by
  have logs := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have power := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6)).comp logs
  filter_upwards [eventually_ge_atTop (1:ℝ),power.eventually_ge_atTop 4,divisor_at_source A₀] with X x1 grows dvs
  let τ := 1/(Real.log (Real.log X))^(1/6:ℝ)
  change 4≤(Real.log (Real.log X))^(1/6:ℝ) at grows
  have pos : 0<(Real.log (Real.log X))^(1/6:ℝ) := by linarith
  have t0 : 0≤τ := by dsimp only [τ];positivity
  have t1 : τ≤1/4 := (one_div_le_one_div_of_le (by norm_num) grows)
  dsimp only []
  intro S u v c N inst uv cp np B T valid reg z U box a V Y C J vx vbd y1 cp' side endpoint size factor
  have xd : (tauMax (2^(v+1)):ℝ)≤X^(τ/6) := by
    apply (dvs v size).trans_eq
    congr 1
    dsimp only [τ];ring
  have bound := source_budget (u:=u) x1 vx vbd t0 t1 y1 cp' side endpoint xd
  have P := HBMTranslatedReducedWeight.harmonic_nonneg (c*B)
  have K : 0≤prefactor c N B := by dsimp only [prefactor];positivity
  have Vp := zero_lt_one.trans_le (x1.trans vx)
  have xp := zero_lt_one.trans_le x1
  have Zp : 0≤∑ t ∈ U,‖a t‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have jp : 0≤J*X*Y := (show 0≤prefactor c N B*(1+2*Real.pi)^6*(∑ t ∈ U,‖a t‖^2) by positivity).trans factor
  have b0 : 0≤largeBudget u v S := by dsimp only [largeBudget];positivity
  apply (HBMTranslatedCompletedEnergy.high uv cp np B T valid reg z U box a).trans
  apply (mul_le_mul factor bound b0 jp).trans_eq
  ring

#print axioms high_source
#print axioms cutoff
#print axioms budget
#print axioms source_budget
#print axioms divisor_at_source
end ThreeCubesResearch.HBMTranslatedSourceRange

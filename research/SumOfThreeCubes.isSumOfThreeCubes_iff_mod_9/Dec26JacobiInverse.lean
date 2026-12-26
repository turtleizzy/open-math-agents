import Dec26AnyLevel

/-! The orientation at the prime of a Jacobi sum. In the residue field
where the sum is nonzero, the character reduces to the inverse of the
(p-1)/3 power. -/

namespace ThreeCubesResearch.AdjustedCubic
open EisensteinResidual CubicJacobi PrimeImage CubicFrobenius Finset

variable {p : ℕ} [hp : Fact p.Prime] {χ : MulChar (ZMod p) Eis}

lemma third_sum_zero {m : ℕ} (hm : 2*m < p-1) :
    ∑ x : ZMod p, x^m * (1-x)^m = 0 := by
  simp_rw [sub_pow,Finset.mul_sum,one_pow,mul_one]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  have h := Finset.mem_range.mp hi
  have hz := FiniteField.sum_pow_lt_card_sub_one (ZMod p) (m+(m-i))
    (by rw [ZMod.card];omega)
  calc
    _ = (∑ x : ZMod p, x^(m+(m-i))) * ((-1)^(i+m)*(m.choose i : ZMod p)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [pow_add]
      ring
    _ = _ := by rw [hz,zero_mul]

lemma jacobi_inverse (sp : p%3=1) (ho : orderOf χ=3)
    (f : Eis →+* ZMod p) (nf : f (jacobiSum χ χ)≠0)
    {x : ZMod p} (hx : x≠0) : f (χ x) * x^((p-1)/3) = 1 := by
  let m := (p-1)/3
  have p2 := hp.out.two_le
  have hm : p-1=m*3 := by dsimp [m];omega
  have hm0 : m≠0 := by omega
  let : NeZero (p-1) := ⟨by omega⟩
  obtain ⟨g,hg⟩ := field_generator p
  have ng := (hg.isUnit (by omega)).ne_zero
  have pr : IsPrimitiveRoot (g^m) 3 := hg.pow (by omega) hm
  have hc : f (χ g)^3=1 := by rw [←map_pow,char_cube ho ng,map_one]
  have h1 : f (χ g)≠1 := by
    intro he
    have hg1 := split_faithful sp f (char_cube ho ng) he
    have huv := generator_order ho hg
    rw [hg1,orderOf_one] at huv
    omega
  have h2 : f (χ g)≠g^m := by
    intro he
    have hall (u : ZMod p) : f (χ u)=u^m := by
      by_cases h : u=0
      · rw [h,MulChar.map_zero,map_zero,zero_pow hm0]
      obtain ⟨i,_,hi⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h)
      rw [←hi,map_pow,map_pow,he,←pow_mul,←pow_mul,mul_comm]
    apply nf
    rw [jacobiSum,map_sum]
    simp_rw [map_mul,hall]
    exact third_sum_zero (by omega)
  have inv : f (χ g) * g^m=1 := by
    obtain ⟨i,hi,hei⟩ := pr.eq_pow_of_pow_eq_one hc
    interval_cases i
    · rw [pow_zero] at hei
      exact (h1 hei.symm).elim
    · rw [pow_one] at hei
      exact (h2 hei.symm).elim
    · rw [←hei,←pow_succ]
      exact pr.pow_eq_one
  obtain ⟨i,_,hi⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)
  change f (χ x) * x^m=1
  rw [←hi,map_pow,map_pow,←pow_mul,mul_comm i m,pow_mul,←mul_pow,inv,one_pow]

#print axioms jacobi_inverse
end ThreeCubesResearch.AdjustedCubic

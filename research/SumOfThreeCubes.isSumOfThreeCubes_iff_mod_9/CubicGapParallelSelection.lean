import CubicGapGoodWidths

/-! The local unit test on a line parallel to the gap shift. Both old
denominator polynomials are translates of the same cubic. -/
namespace ThreeCubesResearch.CubicGapParallelSelection
open CubicGapCrossedGeometry CubicGapGoodWidths CubicGapChordSelection
open Polynomial

noncomputable def along (F : Coefficients) (u v s t : ℤ) : ℤ[X] :=
  C (chart F s t 3)*X^3+C (polar F u v s t)*X^2+C (polar F s t u v)*X+C (chart F u v 3)

theorem eval_along (F : Coefficients) (u v s t k : ℤ) :
    (along F u v s t).eval k=chart F (u+k*s) (v+k*t) 3 := by
  simp [along,polar,chart,TangentPencil.atBinary]
  ring

theorem coeff_along (F : Coefficients) (u v s t : ℤ) :
    (along F u v s t).coeff 3=chart F s t 3 := by
  unfold along
  rw [show C (polar F s t u v)*X=C (polar F s t u v)*X^1 by simp]
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_C,ite_true,ite_false,reduceCtorEq,OfNat.ofNat_ne_zero,not_false_eq_true]
  norm_num

theorem deg_along (F : Coefficients) (u v s t : ℤ) : (along F u v s t).natDegree≤3 := by
  dsimp [along]; compute_degree

private theorem mod_chart (F : Coefficients) {m a b c d : ℤ}
    (hx : a≡c [ZMOD m]) (hy : b≡d [ZMOD m]) : chart F a b 3≡chart F c d 3 [ZMOD m] :=
  CubicGapReturn.form_congr _ _ _ _ hx hy

/-- Along a line of admissible width, one can avoid every prescribed fixed
modulus in the product of the two old denominators, on a whole progression
of parameters k. -/
theorem select_parallel (F : Coefficients) (s t u v j : ℤ)
    (width_mod : (720*chart F s t 3)∣j)
    (old : IsCoprime (chart F (u+s) (v+t) 3) (chart F (u-s) (v-t) 3))
    (small : ∀ p : ℕ, p.Prime → p≤6 → ¬(p:ℤ)∣inputs F s t u v)
    (M : ℕ) (mn : M≠0) :
    ∃ k₀ : ℤ, ∀ i : ℤ,
      let k := k₀+i*M
      IsCoprime (M:ℤ) (inputs F s t (u+j*t+k*s) (v-j*s+k*t)) := by
  let a := u+j*t
  let b := v-j*s
  let P := along F (a+s) (b+t) s t
  let Q := along F (a-s) (b-t) s t
  let D := P*Q
  have deg : D.natDegree≤6 := (natDegree_mul_le ..).trans (Nat.add_le_add (deg_along ..) (deg_along ..))
  have evP (k : ℤ) : P.eval k=chart F (a+k*s+s) (b+k*t+t) 3 := by
    rw [eval_along,show a+s+k*s=a+k*s+s by ring,show b+t+k*t=b+k*t+t by ring]
  have evQ (k : ℤ) : Q.eval k=chart F (a+k*s-s) (b+k*t-t) 3 := by
    rw [eval_along,show a-s+k*s=a+k*s-s by ring,show b-t+k*t=b+k*t-t by ring]
  have evD (k : ℤ) : D.eval k=inputs F s t (a+k*s) (b+k*t) := by
    simp [D,eval_mul,evP,evQ,inputs]
  have adv {p : ℕ} (pj : (p:ℤ)∣j) :
      a≡u [ZMOD (p:ℤ)] ∧ b≡v [ZMOD (p:ℤ)] := by
    obtain ⟨i,hi⟩ := pj
    constructor
    · exact Int.modEq_iff_dvd.mpr ⟨-i*t,by dsimp [a]; linear_combination -t*hi⟩
    · exact Int.modEq_iff_dvd.mpr ⟨i*s,by dsimp [b]; linear_combination s*hi⟩
  have unit (p : ℕ) (hp : p.Prime) : ∃ k : ℤ, ¬(p:ℤ)∣D.eval k := by
    apply local_unit deg p hp
    intro old0
    let φ := Int.castRingHom (ZMod p)
    let : Fact p.Prime := ⟨hp⟩
    have low : 6<p := by
      by_contra! low
      have pd : (p:ℤ)∣720 := by
        exact_mod_cast (show p∣720 from Nat.dvd_factorial hp.pos low)
      obtain ⟨ha,hb⟩ := adv ((dvd_mul_of_dvd_left pd _).trans width_mod)
      have hh := (mod_chart F (ha.add_right s) (hb.add_right t)).mul
        (mod_chart F (ha.sub_right s) (hb.sub_right t))
      apply small p hp low
      apply hh.dvd_iff.mp
      simpa only [evD,zero_mul,add_zero,inputs,Int.cast_id] using old0
    refine ⟨low,?_⟩
    change (P*Q).map φ≠0
    rw [Polynomial.map_mul]
    by_cases bad : (p:ℤ)∣chart F s t 3
    · obtain ⟨ha,hb⟩ := adv ((dvd_mul_of_dvd_right bad _).trans width_mod)
      have co (k : ℤ) (f : ℤ[X]) (hz : f.map φ=0) : (p:ℤ)∣f.eval k := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
        change φ (f.eval k)=0
        rw [←eval_map_apply,hz,eval_zero]
      have apart : ¬((p:ℤ)∣chart F (a+s) (b+t) 3 ∧ (p:ℤ)∣chart F (a-s) (b-t) 3) := by
        rintro ⟨pp,pq⟩
        apply (Nat.prime_iff_prime_int.mp hp).not_isUnit
        exact old.isUnit_of_dvd' ((mod_chart F (ha.add_right s) (hb.add_right t)).dvd_iff.mp pp)
          ((mod_chart F (ha.sub_right s) (hb.sub_right t)).dvd_iff.mp pq)
      apply mul_ne_zero
      · intro ht
        apply apart
        refine ⟨by simpa [evP] using co 0 P ht,?_⟩
        have h := co (-2) P ht
        rw [evP,show a+(-2)*s+s=a-s by ring,show b+(-2)*t+t=b-t by ring] at h
        exact h
      · intro ht
        apply apart
        refine ⟨?_,by simpa [evQ] using co 0 Q ht⟩
        have h := co 2 Q ht
        rw [evQ,show a+2*s-s=a+s by ring,show b+2*t-t=b+t by ring] at h
        exact h
    · have good (x y : ℤ) : (along F x y s t).map φ≠0 := by
        intro hz
        apply bad
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
        change φ (chart F s t 3)=0
        have h := congrArg (fun f : (ZMod p)[X] => f.coeff 3) hz
        simpa only [coeff_map,coeff_along,coeff_zero] using h
      exact mul_ne_zero (good (a+s) (b+t)) (good (a-s) (b-t))
  obtain ⟨k₀,hk⟩ := FlexAvoidance.select D M mn unit
  refine ⟨k₀,fun i => ?_⟩
  have modk : k₀+i*M≡k₀ [ZMOD (M:ℤ)] := Int.modEq_iff_dvd.mpr ⟨-i,by ring⟩
  have hv : D.eval (k₀+i*M)≡D.eval k₀ [ZMOD (M:ℤ)] :=
    Int.modEq_of_dvd (modk.dvd.trans (sub_dvd_eval_sub _ _ _))
  simpa only [evD,a,b] using CubicValueCRT.transfer_coprime hk hv.dvd

#print axioms select_parallel
end ThreeCubesResearch.CubicGapParallelSelection

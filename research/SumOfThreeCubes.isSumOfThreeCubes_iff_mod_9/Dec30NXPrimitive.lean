import Dec30NXCofactor

/-! Primitive reduction over the Eisenstein integers. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary

set_option maxHeartbeats 2000000

theorem middle {v : Vec Eis} (h : denominator v≠0) : v.s≠0 := by
  intro e
  simp [denominator,kappa,e] at h

theorem bezout3 (a b c : Eis) :
    ∃ (g : Eis) (l : Vec Eis), g ∣ a ∧ g ∣ b ∧ g ∣ c ∧
      g=l.r*a+l.s*b+l.t*c := by
  let t := EuclideanDomain.gcd a b
  let g := EuclideanDomain.gcd t c
  let u := EuclideanDomain.gcdA t c
  have h : g ∣ t := EuclideanDomain.gcd_dvd_left _ _
  refine ⟨g,⟨u*EuclideanDomain.gcdA a b,u*EuclideanDomain.gcdB a b,
    EuclideanDomain.gcdB t c⟩,h.trans (EuclideanDomain.gcd_dvd_left _ _),
    h.trans (EuclideanDomain.gcd_dvd_right _ _),EuclideanDomain.gcd_dvd_right _ _,?_⟩
  have m : g=t*u+c*EuclideanDomain.gcdB t c := EuclideanDomain.gcd_eq_gcd_ab _ _
  have k : t=a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b :=
    EuclideanDomain.gcd_eq_gcd_ab _ _
  simp only
  linear_combination m+u*k

theorem factor {v : Vec Eis} (hd : denominator v≠0) :
    ∃ (d : Eis) (w : Vec Eis), d≠0 ∧ Primitive w ∧ v=sc d w := by
  obtain ⟨g,l,⟨a,ha⟩,⟨c,hc⟩,⟨b,hb⟩,e⟩ :=
    bezout3 (star v.r) (star v.t) (star v.s)
  have gn : g≠0 := by
    intro h
    rw [h,zero_mul] at hb
    exact star_ne_zero.mpr (middle hd) hb
  refine ⟨star g,⟨star a,star b,star c⟩,star_ne_zero.mpr gn,⟨l,?_⟩,?_⟩
  · rw [ha,hb,hc] at e
    apply mul_left_cancel₀ gn
    simp only [dot,dual,star_star]
    linear_combination -e
  · have h₁ := congrArg star ha
    have h₂ := congrArg star hb
    have h₃ := congrArg star hc
    simp only [star_star,star_mul] at h₁ h₂ h₃
    apply Vec.ext <;> simp only [sc]
    · linear_combination h₁
    · linear_combination h₂
    · linear_combination h₃

theorem active {d : Eis} {w : Vec Eis}
    (h : denominator (sc d w)≠0) : denominator w≠0 := by
  have hd : modulus (sc d w)≠0 := by
    rw [←show (denominator (sc d w):Eis)=modulus (sc d w) from (modulus_formula _).symm]
    exact Int.cast_ne_zero.mpr h
  intro m
  have g : modulus w=0 := by rw [modulus_formula];exact Int.cast_eq_zero.mpr m
  simp only [modulus,sc,star_mul] at hd
  rw [_root_.mul_comm (star w.r),_root_.mul_comm (star w.s),_root_.mul_comm (star w.t),
    gate_scale] at hd
  exact hd (mul_eq_zero_of_right _ g)

theorem primitive_iso {d : Eis} {w : Vec Eis} (hd : d≠0)
    (h : zeroLine (sc d w)) : zeroLine w := by
  unfold zeroLine
  apply mul_left_cancel₀ (mul_ne_zero hd (star_ne_zero.mpr hd))
  simp only [zeroLine,sc,star_mul] at h
  linear_combination h

#print axioms factor
#print axioms active
#print axioms primitive_iso

end ThreeCubesResearch.NX

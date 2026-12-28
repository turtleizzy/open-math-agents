import Dec28SpinForms

/-! Lifting two Eisenstein coordinates with their determinant prescribed exactly. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

open EisensteinResidual QuadraticAlgebra
open ResidualTransfer (Rel)

variable {m n n' d k : ℤ} {L h u v L' h' u' v' : Eis}

private theorem primitive_pair {a b : ℤ} (hc : IsCoprime m (a^2-a*b+b^2)) :
    ∃ x y : ℤ, x ≡ a [ZMOD m] ∧ y ≡ b [ZMOD m] ∧ IsCoprime x y := by
  let g : ℤ := a.gcd b
  obtain ⟨r,hr⟩ := Int.gcd_dvd_left a b
  obtain ⟨s,hs⟩ := Int.gcd_dvd_right a b
  change a=g*r at hr
  change b=g*s at hs
  have he : IsCoprime g m := hc.symm.of_isCoprime_of_dvd_left (by
    refine ⟨g*(r^2-r*s+s^2),?_⟩
    rw [hr,hs]
    ring)
  obtain ⟨i,j,e⟩ := he
  by_cases hg : g=0
  · rw [hg,mul_zero,zero_add] at e
    rw [hr,hs,hg,zero_mul,zero_mul]
    refine ⟨1,0,Int.modEq_iff_dvd.mpr ⟨-j,?_⟩,Int.ModEq.refl _,isCoprime_one_left⟩
    linear_combination e
  let p := Int.gcdA a b
  let q := Int.gcdB a b
  have h : g=a*p+b*q := Int.gcd_eq_gcd_ab a b
  have h0 : 1=r*p+s*q := by
    apply mul_left_cancel₀ hg
    rw [hr,hs] at h
    linear_combination h
  refine ⟨g*r-m*q,g*s+m*p,Int.modEq_iff_dvd.mpr ⟨q,by rw [hr]; ring⟩,
    Int.modEq_iff_dvd.mpr ⟨-p,by rw [hs]; ring⟩,i*p-j*s,i*q+j*r,?_⟩
  linear_combination e - (i*g+j*m)*h0

theorem lift_primitive (hc : IsCoprime m h.norm) :
    ∃ H : Eis, Rel m H h ∧ IsCoprime H.re H.im := by
  rw [norm_formula] at hc
  obtain ⟨x,y,hx,hy,e⟩ := primitive_pair hc
  exact ⟨⟨x,y⟩,⟨hx,hy⟩,e⟩

theorem exact_area (hc : IsCoprime h.re h.im) (hk : cross h v ≡ k [ZMOD m]) :
    ∃ V : Eis, Rel m V v ∧ cross h V=k := by
  obtain ⟨a,b,hab⟩ := hc
  obtain ⟨t,ht⟩ := hk.dvd
  unfold cross at ht
  let V : Eis := ⟨v.re-m*(t*b),v.im+m*(t*a)⟩
  refine ⟨V,⟨Int.modEq_iff_dvd.mpr ⟨t*b,?_⟩,Int.modEq_iff_dvd.mpr ⟨-(t*a),?_⟩⟩,?_⟩
  · simp only [V]; ring
  · simp only [V]; ring
  · simp only [cross,V]
    linear_combination m*t*hab - ht

theorem fix_area (hc : IsCoprime m h.norm) (hk : cross h v ≡ k [ZMOD m]) :
    ∃ H V : Eis, Rel m H h ∧ Rel m V v ∧ IsCoprime H.re H.im ∧ cross H V=k := by
  obtain ⟨H,ha,hb⟩ := lift_primitive hc
  obtain ⟨V,he,hv⟩ := exact_area hb ((cross_congr ha (Rel.refl _)).trans hk)
  exact ⟨H,V,ha,he,hb,hv⟩

end ThreeCubesResearch.Spin

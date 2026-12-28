import Dec27IDGeneralHard
import UniversalExactSquareDenominator

/-! The universal square denominator triple cannot be the input of a
three-coordinate affine shift to integral coordinates at any positive level. -/
namespace ThreeCubesResearch.ID.Translate

variable {n D a b c x y z e f : ℤ}

theorem Contact.segment (h : Contact n D a b c x y z e f)
    (hn : n≠0) (hf : f≠0) (hc : IsCoprime e f)
    {U V W r : ℤ} (hU : U≠0) (hd : D=U*V*W) (ha : a=U*r)
    (hu : IsCoprime U b) (hv : IsCoprime V (3*(r*b*c)))
    (hnw : IsCoprime V (n*W)) (hp : 0<V) :
    ∃ t : ℤ, V=t^2 := by
  obtain ⟨g,hg⟩ := h.product hn
  have h₁ : V∣f^2 := by
    apply hv.dvd_of_dvd_mul_left
    refine ⟨W*g,?_⟩
    apply mul_left_cancel₀ hU
    rw [ha,hd] at hg
    linear_combination hg
  obtain ⟨j,hj⟩ := h.scalar hc
  have hu' : U∣D := ⟨V*W,by rw [hd,mul_assoc]⟩
  obtain ⟨k,hk⟩ := h.portion hf hc hj hu' ⟨r,ha⟩ hu
  have h₂ : f^2∣n*W*V := by
    refine ⟨k,?_⟩
    apply mul_left_cancel₀ hU
    rw [hd,hk] at hj
    linear_combination hj
  obtain ⟨t,he|he⟩ := Translate.square hp.ne' h₁ h₂ hnw
  · exact ⟨t,he⟩
  · nlinarith [sq_nonneg t]

namespace Universal
open UniversalExactSquareDenominator

theorem obstruct (hn : 0<n)
    (h : Contact n (UniversalExactSquareDenominator.D (K n)) (UniversalExactSquareDenominator.X (K n)) (UniversalExactSquareDenominator.Y (K n)) (UniversalExactSquareDenominator.Z (K n)) x y z e f)
    (hf : f≠0) (hc : IsCoprime e f) : False := by
  let k := K n
  let r := -k^2-12*k-12
  have h₁ : IsCoprime k (3*(n*36)) := ⟨-1,6,by unfold k K;ring⟩
  have hx : IsCoprime k (UniversalExactSquareDenominator.X k) := (X_coprime n).symm.of_isCoprime_of_dvd_left
    ⟨36*k,by change (6*k)^2=k*(36*k);ring⟩
  have hy : IsCoprime k (UniversalExactSquareDenominator.Y k) := by
    rw [show UniversalExactSquareDenominator.Y k= -(UniversalExactSquareDenominator.X k)+k*k^2 by unfold UniversalExactSquareDenominator.Y UniversalExactSquareDenominator.X;ring]
    exact hx.neg_right.add_mul_left_right _
  have hr : IsCoprime k r :=
    ⟨-(54*n*(k+12)+1),-54*n,by unfold r k K;ring⟩
  have hu : IsCoprime k (3*(r*UniversalExactSquareDenominator.X k*UniversalExactSquareDenominator.Y k)) :=
    h₁.of_mul_right_left.mul_right ((hr.mul_right hx).mul_right hy)
  have hk : 0<k := by unfold k K;omega
  obtain ⟨t,ht⟩ := h.cycle.cycle.segment hn.ne' hf hc hk.ne'
    (show UniversalExactSquareDenominator.D k=k*k*36 by unfold UniversalExactSquareDenominator.D;ring) (show UniversalExactSquareDenominator.Z k=k*r by unfold UniversalExactSquareDenominator.Z r;ring)
    hx hu h₁.of_mul_right_right hk
  have hm : t^2%3=0 ∨ t^2%3=1 := by
    rw [sq,Int.mul_emod]
    rcases show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega with he|he|he <;> rw [he] <;> decide
  unfold k K at ht
  omega

theorem no_return {U V W d : ℚ} (hn : 0<n)
    (h : RationalJet n ((UniversalExactSquareDenominator.X (K n):ℚ)/UniversalExactSquareDenominator.D (K n)) ((UniversalExactSquareDenominator.Y (K n):ℚ)/UniversalExactSquareDenominator.D (K n))
      ((UniversalExactSquareDenominator.Z (K n):ℚ)/UniversalExactSquareDenominator.D (K n)) U V W d)
    (hx : (x:ℚ)=U+d*((UniversalExactSquareDenominator.X (K n):ℚ)/UniversalExactSquareDenominator.D (K n)))
    (hy : (y:ℚ)=V+d*((UniversalExactSquareDenominator.Y (K n):ℚ)/UniversalExactSquareDenominator.D (K n)))
    (hz : (z:ℚ)=W+d*((UniversalExactSquareDenominator.Z (K n):ℚ)/UniversalExactSquareDenominator.D (K n))) : False := by
  have he : d=(d.num:ℚ)/(d.den:ℤ) := by rw [Int.cast_natCast,d.num_div_den]
  rw [he] at h hx hy hz
  have hf : (d.den:ℤ)≠0 := by exact_mod_cast d.den_ne_zero
  have hd : UniversalExactSquareDenominator.D (K n)≠0 := pow_ne_zero _ (mul_ne_zero (by decide) (K_ne n))
  exact obstruct hn (h.contact hd hf hx hy hz) hf d.isCoprime_num_den

#print axioms Contact.segment
#print axioms obstruct
#print axioms no_return

end Universal
end ThreeCubesResearch.ID.Translate

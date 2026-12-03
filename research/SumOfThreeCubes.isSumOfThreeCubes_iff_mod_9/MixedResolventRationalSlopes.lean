import MixedResolventGoodPlaces
import MixedResolventChord

/-! Recovery of the chord slope from an integral terminal triple. The two
coefficients in the integral lattice retain their factors at two and three. -/
namespace ThreeCubesResearch.MixedResolventRationalSlopes
open MixedResolventSmallPlaces

def invForm {R : Type*} [CommRing R] (x y z a b : R) : R :=
  (x-y)*b^3 + 3*z*a*b^2 + 3*(x+y)*a^3

theorem inverse_of_chord {R : Type*} [CommRing R] (m u k : R) :
    let r := 2*u+m*k
    invForm (u-m*k+3*r*k^3) (u+2*m*k-3*r*k^3) (m-3*r*k^2) k 1=0 := by
  unfold invForm
  dsimp
  ring

theorem recover {x y z t : ℚ} (ht : invForm x y z t 1=0) :
    let r := x+y
    let m := z+3*r*t^2
    let u := (r-m*t)/2
    (x=u-m*t+3*r*t^3) ∧ (y=u+2*m*t-3*r*t^3) ∧ (z=m-3*r*t^2) ∧
      x^3+y^3+z^3=f m u t := by
  unfold invForm at ht
  dsimp
  constructor
  · linear_combination ht/2
  constructor
  · linear_combination -ht/2
  constructor
  · ring
  · unfold f
    linear_combination ((x-y)-3*(z*t+(x+y)*t^3))*3*(x+y)*ht/4

theorem lattice {x y z a b : ℤ} (hb : b≠0) (primitive : IsCoprime a b) :
    invForm x y z a b=0 ↔ ∃ ρ M : ℤ,
      3*(x+y)=b^2*ρ ∧ x-y= -a*M ∧ 3*z=b*M-ρ*a^2 := by
  unfold invForm
  constructor
  · intro eq
    have d : b^2∣3*(x+y)*a^3 := ⟨-((x-y)*b+3*z*a),by linear_combination eq⟩
    obtain ⟨ρ,hρ⟩ := (primitive.symm.pow_left (m:=2)).pow_right.dvd_of_dvd_mul_right d
    have reduced : b*(x-y)+a*(ρ*a^2+3*z)=0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hb)
      linear_combination eq-a^3*hρ
    obtain ⟨M,hM⟩ := primitive.symm.dvd_of_dvd_mul_left
      (show b∣a*(ρ*a^2+3*z) from ⟨-(x-y),by linear_combination reduced⟩)
    refine ⟨ρ,M,hρ,?_,by linear_combination hM⟩
    apply mul_left_cancel₀ hb
    linear_combination reduced-a*hM
  · rintro ⟨ρ,M,hρ,hd,hz⟩
    linear_combination a^3*hρ+b^3*hd+a*b^2*hz

theorem saturated_lattice {x y z a b : ℤ} (hb : b≠0) (primitive : IsCoprime a b) :
    invForm x y z a b=0 ↔ ∃ R M : ℤ,
      x+y=b^2*R ∧ x-y= -a*M ∧ 3*(z+R*a^2)=b*M := by
  rw [lattice hb primitive]
  constructor
  · rintro ⟨ρ,M,hρ,hd,hz⟩
    have div : (3:ℤ)∣ρ := by
      by_cases h : (3:ℤ)∣b
      · obtain ⟨d,bd⟩ := h
        have a3 : IsCoprime (3:ℤ) a := primitive.symm.of_isCoprime_of_dvd_left ⟨d,bd⟩
        exact a3.pow_right.dvd_of_dvd_mul_right
          (show (3:ℤ)∣ρ*a^2 from ⟨d*M-z,by linear_combination hz+M*bd⟩)
      · have b3 := (Int.prime_iff_natAbs_prime.2 (by decide) : Prime (3:ℤ)).coprime_iff_not_dvd.mpr h
        exact b3.pow_right.dvd_of_dvd_mul_left (show (3:ℤ)∣b^2*ρ from ⟨x+y,hρ.symm⟩)
    obtain ⟨R,hr⟩ := div
    rw [hr] at hρ hz
    refine ⟨R,M,?_,hd,?_⟩
    · apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
      linear_combination hρ
    · linear_combination hz
  · rintro ⟨R,M,hr,hd,hz⟩
    exact ⟨3*R,M,by linear_combination 3*hr,hd,by linear_combination hz⟩

theorem factor_test {x y z a b R M : ℤ} (hr : x+y=b^2*R)
    (hd : x-y= -a*M) (hz : 3*(z+R*a^2)=b*M) :
    let m := z+3*R*a^2
    4*(x^3+y^3+z^3-m^3)=R*(b^3*R-3*m*a)*(b^3*R+3*m*a) := by
  dsimp
  calc
    _ = (x+y)^3+3*(x+y)*(x-y)^2+4*z^3-4*(z+3*R*a^2)^3 := by ring
    _ = (b^2*R)^3+3*R*a^2*(b*M)^2+4*z^3-4*(z+3*R*a^2)^3 := by rw [hr,hd];ring
    _ = _ := by rw [←hz];ring

theorem integer_coordinate {x y z a b : ℤ} (hb : b≠0) (p : IsCoprime a b)
    (eq : invForm x y z a b=0) :
    ∃ m : ℤ, (m:ℚ)=(z:ℚ)+3*((x:ℚ)+y)*((a:ℚ)/b)^2 := by
  obtain ⟨ρ,M,hρ,_,_⟩ := (lattice hb p).mp eq
  refine ⟨z+ρ*a^2,?_⟩
  push_cast
  have h := congrArg (Int.castRingHom ℚ) hρ
  simp at h
  field_simp
  linear_combination -(a:ℚ)^2*h

theorem lattice_value {x y z a b ρ M : ℤ} (hρ : 3*(x+y)=b^2*ρ)
    (hd : x-y= -a*M) (hz : 3*z=b*M-ρ*a^2) :
    108*(x^3+y^3+z^3) =
      b^6*ρ^3+(b*M+2*ρ*a^2)^2*(4*b*M-ρ*a^2) := by
  have e : 108*(x^3+y^3+z^3)=(3*(x+y))^3+27*(3*(x+y))*(x-y)^2+4*(3*z)^3 := by ring
  rw [e,hρ,hd,hz];ring

theorem rational_slope_example :
    invForm (17:ℚ) 8 (-16) (1/5) 1=0 ∧
    (295723/20165:ℚ)^3+(145027/20165:ℚ)^3+(-13:ℚ)^3=1329 ∧
    (-9257/2225:ℚ)^3+(1507/2225:ℚ)^3+(4979/445:ℚ)^3=1329 ∧
    (17:ℤ)^3+8^3+(-16)^3=1329 := by norm_num [invForm]

private theorem seven : ∀ k : ZMod 7, 5*k^2+k-3≠0 := by decide +kernel
private theorem nineteen : ∀ k : ZMod 19, k^3+8*k+11≠0 := by decide +kernel
private theorem five : ∀ k : ZMod 5, -8*k^3+17*k+8≠0 := by decide +kernel

theorem example_no_integer_slope (k : ℤ) :
    invForm 17 8 (-16) k 1≠0 ∧ invForm 17 (-16) 8 k 1≠0 ∧ invForm 8 (-16) 17 k 1≠0 := by
  unfold invForm
  refine ⟨?_,?_,?_⟩
  · intro h
    have factor : (5*k-1)*(5*k^2+k-3)=0 := by
      apply mul_left_cancel₀ (by decide : (3:ℤ)≠0);linear_combination h
    rcases mul_eq_zero.mp factor with h|h
    · omega
    · exact seven k (by exact_mod_cast congrArg (Int.castRingHom (ZMod 7)) h)
  · intro h
    have v : k^3+8*k+11=0 := by
      apply mul_left_cancel₀ (by decide : (3:ℤ)≠0);linear_combination h
    exact nineteen k (by exact_mod_cast congrArg (Int.castRingHom (ZMod 19)) v)
  · intro h
    have v : -8*k^3+17*k+8=0 := by
      apply mul_left_cancel₀ (by decide : (3:ℤ)≠0);linear_combination h
    exact five k (by exact_mod_cast congrArg (Int.castRingHom (ZMod 5)) v)

theorem swap {R : Type*} [CommRing R] (x y z a b : R) :
    invForm y x z (-a) b= -invForm x y z a b := by unfold invForm;ring

private theorem unit_chart : ∀ x y z : ZMod 27, 9*(x-y)=0 → 3*(x^3+y^3+z^3)=0 →
    x^3+y^3+z^3=0 := by decide +kernel

private theorem infinite_chart : ∀ x y z : ZMod 27, 3*(x+y)=0 → 3*(x^3+y^3+z^3)=0 →
    x^3+y^3+z^3=0 := by decide +kernel

/-- The rational-slope construction never gives a level of three-adic valuation two. -/
theorem nine_implies_twentyseven {x y z a b : ℤ} (hb : b≠0) (primitive : IsCoprime a b)
    (eq : invForm x y z a b=0) (nine : 9∣x^3+y^3+z^3) : 27∣x^3+y^3+z^3 := by
  obtain ⟨ρ,M,hρ,hd,hz⟩ := (lattice hb primitive).mp eq
  obtain ⟨e,he⟩ := nine
  have char : (27:ZMod 27)=0 := by decide
  have val : 3*((x:ZMod 27)^3+(y:ZMod 27)^3+(z:ZMod 27)^3)=0 := by
    have v := congrArg (Int.castRingHom (ZMod 27)) he
    simp at v
    linear_combination 3*v+(e:ZMod 27)*char
  by_cases b3 : (3:ℤ)∣b
  · obtain ⟨d,bd⟩ := b3
    have a3 : IsCoprime (3:ℤ) a := primitive.symm.of_isCoprime_of_dvd_left ⟨d,bd⟩
    have div : (3:ℤ)∣ρ := a3.pow_right.dvd_of_dvd_mul_right
      (show (3:ℤ)∣ρ*a^2 from ⟨d*M-z,by linear_combination hz+M*bd⟩)
    obtain ⟨v,hv⟩ := div
    have xy : x+y=9*(d^2*v) := by
      rw [bd,hv] at hρ
      linarith only [hρ]
    have tr := congrArg (Int.castRingHom (ZMod 27)) xy
    simp at tr
    have finished := infinite_chart (x:ZMod 27) y z
      (by linear_combination 3*tr+(d:ZMod 27)^2*(v:ZMod 27)*char) val
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp (by push_cast;exact finished)
  · have dd : (3:ℤ)∣(x-y)*b^3 := ⟨-(z*a*b^2+(x+y)*a^3),by unfold invForm at eq;linear_combination eq⟩
    have hdiff : (3:ℤ)∣x-y :=
      ((Int.prime_iff_natAbs_prime.2 (by decide) : Prime (3:ℤ)).coprime_iff_not_dvd.mpr b3).pow_right.dvd_of_dvd_mul_right dd
    obtain ⟨v,hv⟩ := hdiff
    have tr := congrArg (Int.castRingHom (ZMod 27)) hv
    simp at tr
    have finished := unit_chart (x:ZMod 27) y z (by linear_combination 9*tr+(v:ZMod 27)*char) val
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp (by push_cast;exact finished)

theorem example_input_slice (x y : ℤ) : x^3+y^3+(-13:ℤ)^3≠1329 := by
  intro e
  have eq : x^3+y^3=3526 := by linarith
  have v := congrArg (Int.castRingHom (ZMod 41)) eq
  simp at v
  have tab : ∀ x y : ZMod 41, x^3+y^3=(3526:ℤ) → x+y=0 := by decide +kernel
  have multiple : (41:ℤ)∣x+y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 41).mp
    (by push_cast;exact tab x y v)
  obtain ⟨s,hs⟩ := multiple
  have id : (x+y)*((x+y)^2+3*(x-y)^2)=4*3526 := by linear_combination 4*eq
  have sumpos : 0<x+y := by
    by_contra! h
    have hx := mul_nonpos_of_nonpos_of_nonneg h (show 0≤(x+y)^2+3*(x-y)^2 by positivity)
    omega
  have ge : 41≤x+y := by omega
  have lower : (41:ℤ)^3≤(x+y)^3 := by gcongr
  have hn := mul_nonneg sumpos.le (sq_nonneg (x-y))
  nlinarith only [lower,id,hn]

private def signed2914 : Finset ℤ :=
  (2914:ℕ).divisors.biUnion fun i => ({(i:ℤ),-(i:ℤ)} : Finset ℤ)

private theorem divisor_mem {v : ℤ} (h : v∣2914) : v∈signed2914 := by
  rw [signed2914,Finset.mem_biUnion]
  refine ⟨v.natAbs,Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr h,by decide⟩,?_⟩
  rcases le_or_gt 0 v with e|e
  · simp [abs_of_nonneg e]
  · simp [abs_of_neg e]

private theorem factors2914 : ∀ x∈signed2914, ∀ y∈signed2914, x*y*(-x-y)≠2914 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem integral_split_impossible (x y : ℤ) : x*y*(-x-y)≠2914 := by
  intro h
  have hx : x∣(2914:ℤ) := ⟨y*(-x-y),by linear_combination -h⟩
  have hy : y∣(2914:ℤ) := ⟨x*(-x-y),by linear_combination -h⟩
  exact factors2914 x (divisor_mem hx) y (divisor_mem hy) h

theorem second_example_excludes_integral_slopes (u k : ℤ) : f (-7) u k≠2571 := by
  intro h
  apply integral_split_impossible (2*u-7*k) (-u-7*k)
  unfold f at h
  linear_combination h

open HardQuadraticSecant (On Mark Aligned)

theorem second_example :
    let P : Mark ℚ := ⟨301699/21185,62551/21185,-7,1⟩
    let Q : Mark ℚ := ⟨4919/5725,64706/5725,11914/1145,1⟩
    let T : Mark ℚ := ⟨35,-10,-34,1⟩
    invForm T.x T.y T.z (3/5) 1=0 ∧ On 2571 P ∧ On 2571 Q ∧ On 2571 T ∧ Aligned P Q T := by
  norm_num [invForm,On,Aligned]

end ThreeCubesResearch.MixedResolventRationalSlopes

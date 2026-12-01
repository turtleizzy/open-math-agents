import Mathlib

/-! # Quadratic lifting modulo powers of two -/

namespace PolygonalLift

def F (A B x : ℤ) : ℤ := A*x^2 - B*x

private theorem odd_unit (x : ℤ) (hx : Odd x) (e : ℕ) : IsUnit (x : ZMod (2^e)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  push_cast
  exact (Int.isCoprime_two_left.mpr hx).pow_left

/-- A quadratic with even quadratic coefficient and odd linear coefficient permutes
all dyadic residue classes. The root is given by its nonnegative representative. -/
theorem quadratic_surjective (A B : ℤ) (hA : Even A) (hB : Odd B) (e : ℕ) (r : ℤ) :
    ∃ v : ℤ, 0 ≤ v ∧ v < 2^e ∧ F A B v ≡ r [ZMOD 2^e] := by
  let R := ZMod (2^e)
  let g : R → R := fun x => A*x^2-B*x
  have hinj : Function.Injective g := by
    intro x y h
    have hu0 := odd_unit (A*((x.val:ℤ)+y.val)-B) ((hA.mul_right _).sub_odd hB) e
    have hu : IsUnit ((A:R)*(x+y)-B) := by simpa [R] using hu0
    have heq : (x-y)*((A:R)*(x+y)-B)=0 := by change (A:R)*x^2-B*x=A*y^2-B*y at h; linear_combination h
    obtain ⟨u,hu⟩ := hu
    rw [← hu] at heq
    exact sub_eq_zero.mp (by simpa using congrArg (· * (↑u⁻¹ : R)) heq)
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective hinj (r : R)
  refine ⟨v.val, by positivity, by exact_mod_cast v.val_lt, ?_⟩
  have hz := (ZMod.intCast_eq_intCast_iff (F A B v.val) r (2^e)).mp (by simpa [F, g, R] using hv)
  simpa using hz

private theorem map_congruence (A B : ℤ) {x y m : ℤ} (h : x ≡ y [ZMOD m]) :
    F A B x ≡ F A B y [ZMOD m] := ((h.pow 2).mul_left A).sub (h.mul_left B)

/-- The two-slope construction. `h` is the low modulus, `H` the high modulus;
`digits` bounds the two quotients used to lift the low pair of roots. -/
theorem two_slopes (A B c d C E h H width r : ℤ) (e g : ℕ)
    (hA : Even A) (hB : Odd B) (hC : Odd C)
    (hh : h = 2 * 2^e) (hH : H = 2^g) (hdiv : H ∣ h) (hw : 0 < width)
    (hder : 2*A*d = B*(c-1))
    (identity : ∀ v, F A B (c*v-d) + F A B v = 2*C*F A B v + E)
    (parity : Even (r-E))
    (digits : ∀ z : ℤ, 0 ≤ z → z < H → ∃ i j : ℤ,
      0 ≤ i ∧ 0 ≤ j ∧ width*(i+1) ≤ H ∧ width*(j+1) ≤ H ∧ z ≡ c*i+j [ZMOD H]) :
    ∃ k l : ℤ, 0 ≤ k ∧ 0 ≤ l ∧ width*k < h*H ∧ width*l < h*H ∧
      F A B k + F A B l ≡ r [ZMOD h*H] := by
  have hp : 0 < h := by rw [hh]; positivity
  obtain ⟨b,hb⟩ := parity
  obtain ⟨v,hv0,hv,hvmod⟩ := quadratic_surjective (C*A) (C*B) (hA.mul_left C) (hC.mul hB) e b
  have hlow := (hvmod.mul_left' (c := 2)).add_right E
  have heq : r = 2*b+E := by omega
  have hinit : F A B (c*v-d) + F A B v ≡ r [ZMOD h] := by
    rw [identity, heq, hh]
    convert hlow using 1; unfold F; ring
  let u := (c*v-d) % h
  have hu : u ≡ c*v-d [ZMOD h] := by simp [u, Int.ModEq]
  have hbase := ((map_congruence A B hu).add_right (F A B v)).trans hinit
  obtain ⟨t,ht⟩ := hbase.dvd
  let D := 2*A*v-B
  have hD : Odd (-D) := (((even_two.mul_right A).mul_right v).sub_odd hB).neg
  obtain ⟨z,hz0,hz,hzmod⟩ := quadratic_surjective 0 (-D) (by decide) hD g t
  have hzt : D*z ≡ t [ZMOD H] := by simpa [F,hH] using hzmod
  obtain ⟨i,j,hi,hj,hwi,hwj,hij⟩ := digits z hz0 (by simpa [hH] using hz)
  have hu0 : 0 ≤ u := Int.emod_nonneg _ hp.ne'
  have hul : u < h := Int.emod_lt_of_pos _ hp
  have hvl : v < h := by rw [hh]; omega
  have hsize {v i : ℤ} (hv : v < h) (hi : width*(i+1) ≤ H) : width*(v+h*i) < h*H := by
    calc width*(v+h*i) < width*(h+h*i) := by gcongr
         _ = h*(width*(i+1)) := by ring
         _ ≤ h*H := by gcongr
  refine ⟨u+h*i, v+h*j, by positivity, by positivity, hsize hul hwi, hsize hvl hwj, ?_⟩
  obtain ⟨s,hs⟩ := hzt.dvd
  obtain ⟨w,hw'⟩ := hij.dvd
  obtain ⟨α,hα⟩ := hu.dvd
  obtain ⟨γ,hγ⟩ := hdiv
  apply Int.modEq_iff_dvd.mpr
  refine ⟨s - D*w + 2*A*γ*α*i - A*γ*(i^2+j^2), ?_⟩
  have hDer : 2*A*u-B = c*D-2*A*h*α := by dsimp [D]; linear_combination -2*A*hα - hder
  have hR : r = F A B u + F A B v + h*t := by omega
  have hZ : z = c*i+j-H*w := by omega
  have hT : t = D*z + H*s := by omega
  rw [hR, hT, hZ]
  unfold F
  rw [hγ] at hDer ⊢
  dsimp [D] at hDer ⊢
  linear_combination -(H*γ)*i*hDer

/-- Euclidean division supplies short digits whenever the slope exceeds the
width and the period is at least their product. -/
theorem positive_digits (c H width : ℤ) (hw : 0 < width) (hc : width < c) (hH : width*c ≤ H)
    (z : ℤ) (hz : 0 ≤ z) (hzH : z < H) : ∃ i j : ℤ,
    0 ≤ i ∧ 0 ≤ j ∧ width*(i+1) ≤ H ∧ width*(j+1) ≤ H ∧ z ≡ c*i+j [ZMOD H] := by
  have hc0 : 0 < c := by omega
  let i := z / c
  let j := z % c
  have hi : 0 ≤ i := Int.ediv_nonneg hz hc0.le
  have hj : 0 ≤ j := Int.emod_nonneg z hc0.ne'
  have hjc : j < c := Int.emod_lt_of_pos z hc0
  have heq : z = c*i+j := by dsimp [i,j]; exact (Int.mul_ediv_add_emod _ _).symm
  refine ⟨i,j,hi,hj,?_,(mul_le_mul_of_nonneg_left (by omega) hw.le).trans hH,heq ▸ Int.ModEq.refl _⟩
  by_cases h : i < width
  · exact (mul_le_mul_of_nonneg_left (by omega : i+1 ≤ c) hw.le).trans hH
  · have hmul := mul_le_mul_of_nonneg_right (by omega : width+1 ≤ c) hi
    nlinarith only [hmul, h, hzH, hj, heq]

/-- Split a dyadic modulus into two factors whose exponents differ by at most one. -/
theorem dyadic_scales (a : ℕ) (ha : 1 ≤ a) :
    ∃ e g : ℕ, ∃ h H : ℤ, h = 2*2^e ∧ H = 2^g ∧ H ∣ h ∧ h*H = 2^a ∧ g = a/2 := by
  let b := (a+1)/2
  let g := a/2
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hgb : g ≤ b := by dsimp [g,b]; omega
  have hsum : b+g=a := by dsimp [g,b]; omega
  refine ⟨b-1,g,2^b,2^g,?_,rfl,pow_dvd_pow (2:ℤ) hgb,?_,rfl⟩
  · nth_rw 1 [show b = b-1+1 by omega]; rw [pow_succ']
  · rw [← pow_add,hsum]

/-- Dyadic windows `M² < 2n`, `n ≤ 2M²` cover the entire tail from any starting exponent. -/
theorem dyadic_window (a₀ n : ℕ) (hn : (2^a₀)^2 < 2*n) :
    ∃ a ≥ a₀, (2^a)^2 < 2*n ∧ n ≤ 2*(2^a)^2 := by
  let P := fun a : ℕ => a₀ ≤ a ∧ n ≤ 2*(2^a)^2
  have hex : ∃ a, P a := by
    refine ⟨a₀+n, by omega, ?_⟩
    have h := Nat.lt_two_pow_self (n := a₀+n)
    nlinarith only [h, Nat.zero_le a₀, Nat.one_le_two_pow (n := a₀+n)]
  let a := Nat.find hex
  obtain ⟨ha, htop⟩ := Nat.find_spec hex
  refine ⟨a,ha,?_,htop⟩
  by_cases he : a=a₀
  · rwa [he]
  obtain ⟨b,hb⟩ : ∃ b, a=b+1 := ⟨a-1,by omega⟩
  have hnot : ¬ P b := Nat.find_min hex (by omega : b<a)
  have hlt : 2*(2^b)^2 < n := by
    by_contra! ht
    exact hnot ⟨by omega,ht⟩
  rw [hb,pow_succ (2 : ℕ) b]
  nlinarith only [hlt]

end PolygonalLift

import MonicDirectionIndex
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Splitting of index divisors and bounded-index reconstruction on one level. -/
namespace ThreeCubesResearch.MonicDirectionIndexFactors

theorem primitive_bound {t n d b u w g : ℤ} (hq : t^2-8*u=d*b^2)
    (hn : n=t^3-3*u*w) (ht : g∣t) (hb : g∣b) : g^2∣8*n := by
  obtain ⟨i,hi⟩:=ht
  obtain ⟨j,hj⟩:=hb
  refine ⟨8*g*i^3-3*(i^2-d*j^2)*w,?_⟩
  rw [hn,hi]
  rw [hi,hj] at hq
  linear_combination 3*w*hq

theorem norm_form {t d b u a : ℤ} (hq : t^2-8*u=d*b^2) (ha : a=t^2-2*u) :
    4*a=3*t^2+d*b^2 := by linear_combination hq+4*ha

private theorem residue_split {K : Type*} [Field K] {a b d t : K} (h : 4*a=3*t^2+d*b^2)
    (ha : a=0) (hb : b≠0) : IsSquare (-3*d) := by
  refine ⟨3*t/b,?_⟩
  rw [ha] at h
  field_simp
  linear_combination 3*h

theorem split_or_divides_scale (p : ℕ) [Fact p.Prime] {t d b u a : ℤ}
    (hq : t^2-8*u=d*b^2) (ha : a=t^2-2*u) (hp : (p:ℤ)∣a)
    (hb : ¬(p:ℤ)∣b) : IsSquare ((-3*d:ℤ):ZMod p) := by
  have h:=(norm_form hq ha)
  have hc : 4*(a:ZMod p)=3*(t:ZMod p)^2+(d:ZMod p)*(b:ZMod p)^2 := by exact_mod_cast congrArg (fun i : ℤ => (i:ZMod p)) h
  have haz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp
  have hbn : (b:ZMod p)≠0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  push_cast
  exact residue_split hc haz hbn

theorem inert_prime_square_in_level (p : ℕ) [hp : Fact p.Prime] (hp5 : 5≤p)
    {t n d b u w a : ℤ} (hq : t^2-8*u=d*b^2) (hn : n=t^3-3*u*w)
    (ha : a=t^2-2*u) (hpa : (p:ℤ)∣a) (hi : ¬IsSquare ((-3*d:ℤ):ZMod p)) :
    (p:ℤ)^2 ∣ n := by
  have hb : (p:ℤ)∣b := by
    by_contra hb
    exact hi (split_or_divides_scale p hq ha hpa hb)
  have h3 : (3:ZMod p)≠0 := by
    have h : ¬p∣3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact fun hz => h ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have ht : (p:ℤ)∣t := by
    have h:=(norm_form hq ha)
    have hc : 4*(a:ZMod p)=3*(t:ZMod p)^2+(d:ZMod p)*(b:ZMod p)^2 := by exact_mod_cast congrArg (fun i : ℤ => (i:ZMod p)) h
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpa,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb] at hc
    have hz : (t:ZMod p)=0 := by simpa [h3] using hc.symm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have h8 : IsCoprime (p:ℤ) 8 := by
    have h2 : ¬p∣2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have c : IsCoprime (p:ℤ) 2 := (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr
      (by exact_mod_cast h2)
    convert c.pow_right (n:=3) using 1; norm_num
  exact (h8.pow_left (m:=2)).dvd_of_dvd_mul_left (primitive_bound hq hn ht hb)

theorem signed_divisor {n t q u w : ℤ} (hq : t^2-8*u=q) (hn : n=t^3-3*u*w) :
    u∣n^2-q^3 := by
  refine ⟨-3*w*(n+t^3)+8*(t^4+t^2*q+q^2),?_⟩
  linear_combination (n+t^3)*hn + (t^4+t^2*q+q^2)*hq

theorem reconstruct_iff (n q : ℤ) :
    (∃ t r v : ℤ, q=t^2-8*r*v ∧ n=t^3-3*(r*v)*(2*t-r-v)) ↔
    ∃ u t w j : ℤ, u∣n^2-q^3 ∧ t^2=q+8*u ∧ n=t^3-3*u*w ∧
      j^2=(2*t-w)^2-4*u ∧ Even (2*t-w-j) := by
  constructor
  · rintro ⟨t,r,v,hq,hn⟩
    refine ⟨r*v,t,2*t-r-v,r-v,signed_divisor (by linear_combination -hq) hn,
      by linear_combination -hq,hn,by ring, v,by ring⟩
  · rintro ⟨u,t,w,j,_,ht,hn,hj,k,hk⟩
    have hf : (k+j)*k=u := by
      have h : 2*t-w=2*k+j := by omega
      rw [h] at hj
      nlinarith only [hj]
    refine ⟨t,k+j,k,?_,?_⟩
    · linear_combination -ht + 8*hf
    · have hw : 2*t-(k+j)-k=w := by omega
      rw [hf,hw,hn]

theorem cusp_identities {t r v n m d : ℤ} (hn : n=t^3-3*(r*v)*(2*t-r-v))
    (hd : d=t^2-8*r*v) (hm : m=t^2-2*r*v) :
    4*m-d=3*t^2 ∧ 2*(t^3-n)=3*(t^2-m)*(2*t-r-v) := by
  constructor
  · linear_combination 4*hm-hd
  · linear_combination -2*hn+3*(2*t-r-v)*hm

theorem mordell_pair_sum {x y z n : ℤ} (h : n=x^3+y^3+z^3) :
    let w:=x+y
    (36*w^2*(x-y))^2=(-12*w*z)^3+432*w^3*(4*n-w^3) := by
  dsimp; rw [h]; ring

theorem central_gap {n t r v : ℤ} (hn : n=t^3-3*(r*v)*(2*t-r-v))
    (hc : 24*|r*v|≤t^2) (hlarge : 4*|n|≤|t|^3) :
    min |r| |v| * |t|^3 ≤ 12*(r*v)^2 := by
  have hp : |t|^2=t^2 := sq_abs t
  have hformula : t^3=(n+6*(r*v)*t)+ -(3*(r*v)*(r+v)) := by linear_combination -hn
  have htri : |t|^3≤|n| +6*|r*v| *|t| +3*|r*v| *(|r| +|v|) := by
    calc
      |t|^3=|t^3| := (abs_pow _ _).symm
      _ = |(n+6*(r*v)*t)+ -(3*(r*v)*(r+v))| := by rw [hformula]
      _ ≤ |n+6*(r*v)*t| +|-(3*(r*v)*(r+v))| := abs_add_le _ _
      _ ≤ (|n| +|6*(r*v)*t|)+|-(3*(r*v)*(r+v))| := by gcongr; exact abs_add_le _ _
      _ ≤ |n| +6*|r*v| *|t| +3*|r*v| *(|r| +|v|) := by
        rw [abs_neg,abs_mul (6*(r*v)),abs_mul (3*(r*v)),abs_mul 6,abs_mul 3]
        norm_num
        gcongr
        exact abs_add_le _ _
  have hab := mul_le_mul_of_nonneg_right (hc.trans_eq hp.symm) (abs_nonneg t)
  have ht : |t|^3 ≤ 6*|r*v| *(|r| +|v|) := by nlinarith only [htri,hlarge,hab]
  let L:=min |r| |v|
  have hL : 0≤L := le_min (abs_nonneg _) (abs_nonneg _)
  have hLr : L≤|r| := min_le_left _ _
  have hLv : L≤|v| := min_le_right _ _
  have hsum : L*(|r| +|v|) ≤ 2*|r*v| := by
    rw [abs_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hLr (abs_nonneg v),
      mul_le_mul_of_nonneg_right hLv (abs_nonneg r)]
  have he := mul_le_mul_of_nonneg_left ht hL
  have hf := mul_le_mul_of_nonneg_left hsum (abs_nonneg (r*v))
  change L*|t|^3≤_
  nlinarith only [he,hf,sq_abs (r*v)]

#print axioms central_gap
#print axioms primitive_bound
#print axioms norm_form
#print axioms split_or_divides_scale
#print axioms inert_prime_square_in_level
#print axioms signed_divisor
#print axioms reconstruct_iff
#print axioms cusp_identities
#print axioms mordell_pair_sum
end ThreeCubesResearch.MonicDirectionIndexFactors

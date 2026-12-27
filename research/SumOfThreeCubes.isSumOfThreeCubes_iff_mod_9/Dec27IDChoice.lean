import Dec27IDParity
import Dec27IDHeight

/-! The parameter choices give simultaneous denominator control and size bounds. -/
namespace ThreeCubesResearch.ID.Sextic.Scale
open GUCone.Approx

def budget (n m : ℤ) := (|n|+1)*(108*m)^3

structure Parameters (n m s b e w k r : ℤ) : Prop where
  sign : s=1 ∨ s = -1
  val : r=3 ∨ r=9
  scale : |b| ≤ 108*m
  unit : IsCoprime (6*m) b
  eq : M e w k = s*n*b^3
  hf : IsCoprime (2*m) (F e w k)
  three : 3*r ∣ P e w k ∧ 3*r ∣ B e w k ∧ 3*r ∣ C e w k ∧
    3*r ∣ F e w k ∧ ¬ 3*r*3 ∣ F e w k
  small : Small (108*m) (budget n m) e w k

variable {n m s b e w k r : ℤ}

private theorem bounds (hm : 0 < m) (hs : s=1 ∨ s = -1)
    (hb : |b| ≤ 108*m) (he : e=1 ∨ e=2) (ht : 0 < e*w)
    (ht' : e*w < 108*m) (hN : M e w k = s*n*b^3) :
    Small (108*m) (budget n m) e w k := by
  have hk := show 1 ≤ e from by omega
  have hw := show 1 ≤ w from by rcases he with h|h <;> rw [h] at ht <;> omega
  have h1 : (108*m)^3 ≤ budget n m := by
    unfold budget
    nlinarith [mul_nonneg (abs_nonneg n) (show 0 ≤ (108*m)^3 by positivity)]
  have h2 : 1 ≤ budget n m := le_trans (one_le_pow₀ (by omega : 1 ≤ 108*m)) h1
  have h3 : |M e w k| ≤ budget n m := by
    rw [hN,abs_mul,abs_mul,abs_pow,show |s|=1 by rcases hs with h|h <;> rw [h] <;> decide,
      one_mul]
    unfold budget
    gcongr
    omega
  refine ⟨by omega,h1,hw,hk,by omega,by omega,?_,h3⟩
  have h4 : |(e*w+1)^3| ≤ (108*m)^3 := by
    rw [abs_pow, abs_of_pos (by omega : 0 < e*w+1)]
    gcongr
    omega
  have h5 : |3*e*k| ≤ |M e w k| + 2 + |(e*w+1)^3| := by
    have hh : 3*e*k = M e w k + 2 - (e*w+1)^3 := by unfold M; ring
    rw [hh]
    refine le_trans (abs_sub _ _) ?_
    gcongr
    simpa only [abs_of_pos (by decide : (0:ℤ)<2)] using abs_add_le (M e w k) 2
  rw [abs_mul,abs_of_pos (by omega : 0 < 3*e)] at h5
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (abs_nonneg k)]

theorem choose (n m : ℤ) (hm : 0 < m) (hc : IsCoprime m 6)
    (h4 : n%9 ≠ 4) (h5 : n%9 ≠ 5) :
    ∃ s b e w k r : ℤ, Parameters n m s b e w k r := by
  obtain ⟨s,a,v,r,hs,ha,hseed⟩ := signedSeed n h4 h5
  obtain ⟨b,e,hb,hb',h27,hb6,hp⟩ := adjust (s*n) hm hc
  let N := s*n*b^3
  have hn : N ≡ a [ZMOD 27] := by
    simpa only [N,one_pow,mul_one] using ha.mul (h27.pow 3)
  have he : e=1 ∨ e=2 := hp.imp And.left And.left
  obtain ⟨t,ht,ht',ht4,ht27,hg⟩ := choose_parameter N v e he hm hc
  obtain ⟨w,k,hw,hk,h2⟩ := build hseed hn hp ht4 ht27
  rw [← hw] at ht ht' ht27 hg
  have hgood := hg.2
  rw [← hk,axis_eval] at hgood
  have hE := hgood.of_isCoprime_of_dvd_right (dvd_mul_left (E e w k) (81*e^3))
  have hcw := hg.1.of_isCoprime_of_dvd_right (dvd_mul_left w e)
  have h3 : IsCoprime m 3 := hc.of_isCoprime_of_dvd_right (by decide)
  have hf : IsCoprime m (F e w k) :=
    (h3.mul_right hcw.pow_right).mul_right hE
  have hbb : |b| ≤ 108*m := by rw [abs_of_pos hb]; omega
  have hn' : M e w k ≡ a [ZMOD 27] := hk ▸ hn
  exact ⟨s,b,e,w,k,r,hs,hseed.1,hbb,hb6,hk,h2.mul_left hf,hseed.three ht27 hn',
    bounds hm hs hbb he ht ht' hk⟩

#print axioms choose

end ThreeCubesResearch.ID.Sextic.Scale

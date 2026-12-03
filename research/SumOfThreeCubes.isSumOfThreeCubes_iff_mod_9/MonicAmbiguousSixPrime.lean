import MonicDirectionIndexFactors
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree

/-! Arithmetic checks for conjugation-invariant Cardano ideals at level 6p. -/
namespace ThreeCubesResearch.MonicAmbiguousSixPrime
open Polynomial

def level (t r v : ℤ) := t^3-6*(r*v)*t+3*(r*v)*(r+v)

def images (p j : ℤ) := p=36*j^3-6*j+1 ∨ p=36*j^3-6*j-1 ∨
  p=36*j^3+12*j+1 ∨ p=36*j^3+12*j-1

theorem ambiguous_at_root {c t : ℤ} (hc : c≠0) :
    c^3∣(t^3-3*c*t)^2 ↔ c∣t^2 := by
  constructor
  · rintro ⟨k,hk⟩
    let z : ℚ := (t:ℚ)^2/c
    let f : ℤ[X] := X^3-C 6*X^2+C 9*X-C k
    have hc' : (c:ℚ)≠0 := by exact_mod_cast hc
    have hk' : ((t:ℚ)^3-3*c*t)^2=c^3*(k:ℚ) := by exact_mod_cast hk
    have hroot : aeval z f=0 := by
      simp only [f,z,map_sub,map_add,map_pow,map_mul,aeval_X,aeval_C]
      norm_num
      field_simp
      linear_combination hk'
    obtain ⟨a,ha,_⟩:=exists_integer_of_is_root_of_monic (show f.Monic by dsimp [f]; monicity!) hroot
    have ha' : (t:ℚ)^2=(c:ℚ)*a := by
      change (t:ℚ)^2/c=(a:ℚ) at ha
      field_simp at ha
      linear_combination ha
    exact ⟨a,by exact_mod_cast ha'⟩
  · rintro ⟨a,ha⟩
    refine ⟨a*(a-3)^2,?_⟩
    linear_combination (t^4+c*a*t^2+c^2*a^2-6*c*(t^2+c*a)+9*c^2)*ha

theorem product_divides_level {n t r v : ℤ} (hn : n=level t r v) (h : 2*(r*v)∣t^2) :
    r*v∣n := by
  obtain ⟨j,hj⟩:=h
  exact ⟨2*j*t-6*t+3*(r+v),by dsimp [level] at hn; linear_combination hn+t*hj⟩

theorem hard_residues {p n t r v : ℤ} (hp : ¬3∣p) (hn : n=6*p) (h : n=level t r v) :
    6∣t ∧ 3∣r*v-1 := by
  have H : 6*p=level t r v := hn.symm.trans h
  have P0 : (3:ℤ)∣p ↔ (3*(p:ZMod 9))=0 := by
    constructor
    · intro he
      have hv : (9:ℤ)∣3*p := by omega
      simpa only [Int.cast_mul,Int.cast_ofNat] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hv
    · intro he
      have h9 : (9:ℤ)∣3*p := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact he)
      omega
  have e9 : 6*(p:ZMod 9)=(t:ZMod 9)^3-6*(r*v)*t+3*(r*v)*(r+v) := by
    dsimp [level] at H; exact_mod_cast congrArg (fun i:ℤ => (i:ZMod 9)) H
  have tab : ∀ (P T R V : ZMod 9), 3*P≠0 →
      6*P=T^3-6*(R*V)*T+3*(R*V)*(R+V) → 3*T=0 ∧ 3*(R*V-1)=0 := by decide +revert +kernel
  obtain ⟨H3,Hu⟩:=tab _ _ _ _ (fun h => hp (P0.mpr h)) e9
  have h3 : (9:ℤ)∣3*t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact H3)
  have hu : (9:ℤ)∣3*(r*v-1) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact Hu)
  have e2 : 6*(p:ZMod 2)=(t:ZMod 2)^3-6*(r*v)*t+3*(r*v)*(r+v) := by
    dsimp [level] at H; exact_mod_cast congrArg (fun i:ℤ => (i:ZMod 2)) H
  have two : ∀ (P T R V : ZMod 2),
      6*P=T^3-6*(R*V)*T+3*(R*V)*(R+V) → T=0 := by decide +revert +kernel
  have ht : (2:ℤ)∣t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (two _ _ _ _ e2)
  omega

theorem height_cut {p y : ℤ} (hp : 29≤p) (hy : p≤y)
    (h : y^3 ≤ 6*p+12*p*y+6*p*(2*p+1)) : False := by
  have h1 : 12*p*y≤12*y^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (by omega : 0≤y)]
  have h2 : 12*p^2≤12*y^2 := by
    nlinarith only [sq_nonneg (y-p),mul_nonneg (sub_nonneg.mpr hy) (by omega : 0≤p)]
  have h3 : 12*p≤ y^2 := by
    nlinarith only [hy,hp,mul_nonneg (show 0≤y-12 by omega) (by omega : 0≤y)]
  have h4 := mul_nonneg (show 0≤y-29 by omega) (sq_nonneg y)
  nlinarith only [h,h1,h2,h3,h4,sq_pos_of_pos (show 0<y by omega)]

theorem small_rows (p t r v j : ℤ) (ht : t=6*j)
    (h : 6*p=level t r v) (small : |r*v|≤2) (unit : 3∣r*v-1) : images p j := by
  have hu : r*v=1 ∨ r*v= -2 := by have hh:=abs_le.mp small; omega
  have hr1 : r≠0 := by rintro rfl; simp at hu
  have hv1 : v≠0 := by rintro rfl; simp at hu
  have hr : |r|≤2 := by
    have h1 : 1≤|v| := abs_pos.mpr hv1
    have h2:=mul_le_mul_of_nonneg_left h1 (abs_nonneg r)
    rw [abs_mul] at small; omega
  have hv : |v|≤2 := by
    have h1 : 1≤|r| := abs_pos.mpr hr1
    have h2:=mul_le_mul_of_nonneg_left h1 (abs_nonneg v)
    rw [abs_mul,mul_comm] at small; omega
  obtain ⟨hr',hr''⟩:=abs_le.mp hr
  obtain ⟨hv',hv''⟩:=abs_le.mp hv
  interval_cases r <;> interval_cases v <;> norm_num at hu <;> subst t <;>
    dsimp [level] at h <;> ring_nf at h <;> dsimp [images] <;> omega

theorem positive_construct {p j : ℤ} (h : images p j) :
    ∃ r v : ℤ, 6*p=level (6*j) r v ∧ 2*(r*v)∣(6*j)^2 := by
  rcases h with h|h|h|h
  · exact ⟨1,1,by dsimp [level]; linear_combination 6*h,18*j^2,by ring⟩
  · exact ⟨-1,-1,by dsimp [level]; linear_combination 6*h,18*j^2,by ring⟩
  · exact ⟨1,-2,by dsimp [level]; linear_combination 6*h,-9*j^2,by ring⟩
  · exact ⟨-1,2,by dsimp [level]; linear_combination 6*h,-9*j^2,by ring⟩

theorem mod29 (j : ZMod 29) :
    ∀ c ∈ ({-6,12}:Finset (ZMod 29)), ∀ e ∈ ({-1,1}:Finset (ZMod 29)),
    36*j^3+c*j+e≠7 ∧ 36*j^3+c*j+e≠ -7 := by decide +revert +kernel

private theorem abs_bound {a b : ℤ} (h : a∣b) (hb : b≠0) : |a|≤|b| := by
  exact Int.le_of_dvd (abs_pos.mpr hb) (by simpa only [abs_dvd,dvd_abs] using h)

private theorem big_prime_factor {p r v : ℤ} (hp : 29≤p) (h : p∣r) (hr : r≠0)
    (hu : |r*v|≤2*p) (hs : |r+v|≤2) : False := by
  have hpr := abs_bound h hr
  rw [abs_of_nonneg (by omega)] at hpr
  rw [abs_mul] at hu
  have hval : |v|≤2 := by
    by_contra! hh
    have h1 := mul_le_mul_of_nonneg_right hpr (abs_nonneg v)
    have h2 := mul_nonneg (show 0≤|v|-3 by omega) (show 0≤p by omega)
    nlinarith only [h1,h2,hu,hp]
  have htriangle : |r|≤|r+v| + |v| := by
    simpa only [add_neg_cancel_right,abs_neg] using abs_add_le (r+v) (-v)
  omega

theorem full_classification (p : ℕ) (hp : p.Prime) (hp29 : 29≤p) :
    (∃ t r v : ℤ, 6*(p:ℤ)=level t r v ∧ 2*(r*v)∣t^2) ↔ ∃ j : ℤ, images p j := by
  constructor
  · rintro ⟨t,r,v,hn,hc⟩
    have pp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    have h29 : 29≤(p:ℤ) := by exact_mod_cast hp29
    have p3 : ¬(3:ℤ)∣p := by
      have h3 : ¬3∣p := fun h => by
        have he := (Nat.dvd_prime hp).mp h
        omega
      exact_mod_cast h3
    obtain ⟨⟨j,hj⟩,hmod⟩:= hard_residues p3 rfl hn
    have co : IsCoprime (r*v) 3 :=
      ((show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.mpr (by omega : ¬(3:ℤ)∣r*v)).symm
    have hdiv : r*v ∣ 2*(p:ℤ) := by
      apply co.dvd_of_dvd_mul_left
      rw [show (3:ℤ)*(2*p)=6*p by ring]
      exact product_divides_level hn hc
    have cap := abs_bound hdiv (by positivity)
    rw [abs_of_nonneg (show 0 ≤ 2*(p:ℤ) by positivity)] at cap
    have uv : r*v≠0 := by intro h; rw [h] at hmod; norm_num at hmod
    have hr := (mul_ne_zero_iff.mp uv).1
    have hv := (mul_ne_zero_iff.mp uv).2
    have hmin : ¬(p:ℤ)∣r*v := by
      intro hpu
      have hpt : (p:ℤ)∣t := pp.dvd_of_dvd_pow (hpu.trans ((dvd_mul_left (r*v) 2).trans hc))
      have habs : |r+v|≤2*(p:ℤ)+1 := by
        have hc' := mul_nonneg (show 0≤|r|-1 by have := abs_pos.mpr hr; omega)
          (show 0≤|v|-1 by have := abs_pos.mpr hv; omega)
        have h1 := abs_add_le r v
        rw [abs_mul] at cap
        nlinarith only [h1,hc',cap]
      have tz : t=0 := by
        by_contra h0
        have atp := abs_bound hpt h0
        rw [abs_of_nonneg (show (0:ℤ)≤p by positivity)] at atp
        apply height_cut h29 atp
        have ht3 : t^3=(6*(p:ℤ)+6*(r*v)*t) + -(3*(r*v)*(r+v)) := by
          unfold level at hn
          linear_combination -hn
        calc
          |t|^3=|t^3| := (abs_pow _ _).symm
          _≤|6*(p:ℤ)+6*(r*v)*t| + |-(3*(r*v)*(r+v))| := by
            rw [ht3]; apply abs_add_le
          _≤(|6*(p:ℤ)| + |6*(r*v)*t|) + |-(3*(r*v)*(r+v))| := by gcongr; exact abs_add_le _ _
          _≤_ := by
            rw [abs_neg,abs_of_nonneg (show (0:ℤ)≤6*p by positivity),abs_mul (6*(r*v)),
              abs_mul (3*(r*v)),abs_mul 6,abs_mul 3]
            norm_num
            rw [abs_mul] at cap
            nlinarith only [mul_le_mul_of_nonneg_right cap (abs_nonneg t),
              mul_le_mul_of_nonneg_right cap (abs_nonneg (r+v)),
              mul_le_mul_of_nonneg_left habs (show (0:ℤ)≤p by positivity)]
      have hprod : (r*v)*(r+v)=2*(p:ℤ) := by
        rw [tz] at hn; unfold level at hn; nlinarith only [hn]
      have hpabs := abs_bound hpu uv
      rw [abs_of_nonneg (show (0:ℤ)≤p by positivity)] at hpabs
      have eqabs := congrArg abs hprod
      rw [abs_mul,abs_of_nonneg (show (0:ℤ)≤2*p by positivity)] at eqabs
      have hs : |r+v|≤2 := by
        by_contra! hbig
        have ha := mul_le_mul_of_nonneg_right hpabs (abs_nonneg (r+v))
        have hb := mul_nonneg (show 0≤|r+v|-3 by omega) (show (0:ℤ)≤p by positivity)
        nlinarith only [ha,hb,eqabs,h29]
      rcases pp.dvd_or_dvd hpu with h|h
      · exact big_prime_factor h29 h hr cap hs
      · exact big_prime_factor (r:=v) (v:=r) h29 h hv (by rwa [mul_comm v r]) (by rwa [add_comm v r])
    have div2 : r*v∣2 := (pp.coprime_iff_not_dvd.mpr hmin).symm.dvd_of_dvd_mul_right hdiv
    exact ⟨j,small_rows p t r v j hj hn (by simpa using abs_bound div2 (by decide)) hmod⟩
  · rintro ⟨j,hj⟩
    obtain ⟨r,v,hn,hc⟩:=positive_construct hj
    exact ⟨6*j,r,v,hn,hc⟩

#print axioms full_classification
#print axioms ambiguous_at_root
#print axioms product_divides_level
#print axioms hard_residues
#print axioms height_cut
#print axioms small_rows
#print axioms positive_construct
#print axioms mod29
end ThreeCubesResearch.MonicAmbiguousSixPrime

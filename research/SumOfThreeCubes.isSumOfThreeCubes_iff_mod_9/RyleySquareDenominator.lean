import RationalFamily
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Common denominators in the rational family displayed by `isSumOfThreeCubesRat_any`. -/
namespace ThreeCubesResearch.RyleySquareDenominator

def first (r : ℚ) := (r^6+45*r^4-81*r^2+27)/(6*r*(r^2+3)^2)

def third (r : ℚ) := (r^2+6*r+3)*(-r^2+6*r-3)/(6*r*(r^2+3))

def H (n t : ℚ) := (n^2+3*t^6)/(6*n*t^2)

theorem source (r : ℚ) (hr : r ≠ 0) :
    first r+middle r+third r=6*r/(r^2+3) ∧
    first r+middle r=(r^2+3)/(6*r) ∧ first r+third r=12*r^3/(r^2+3)^2 := by
  have hd : r^2+3≠0 := by positivity
  unfold first middle third
  exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

theorem normalize (n t : ℚ) (hn : n≠0) (ht : t≠0) :
    let r:=n/t^3
    t*(first r+middle r+third r)=t^2/H n t ∧
    t*(first r+middle r)=H n t ∧ t*(first r+third r)=n/(3*(H n t)^2) := by
  dsimp only
  obtain ⟨h1,h2,h3⟩ := source (n/t^3) (div_ne_zero hn (pow_ne_zero _ ht))
  rw [h1,h2,h3]
  unfold H
  have hd : n^2+3*t^6≠0 := by positivity
  have he : (n/t^3)^2+3≠0 := by positivity
  exact ⟨by field_simp, by field_simp, by field_simp; ring⟩

def Clears (L : ℤ) (x y z : ℚ) := ∃ j k l : ℤ,
  (L:ℚ)*x=j ∧ (L:ℚ)*y=k ∧ (L:ℚ)*z=l

theorem unimodular (L : ℤ) (x y z : ℚ) :
    Clears L x y z ↔ Clears L (x+y+z) (x+y) (x+z) := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc⟩
    exact ⟨a+b+c,a+b,a+c,by push_cast; linear_combination ha+hb+hc,
      by push_cast; linear_combination ha+hb,by push_cast; linear_combination ha+hc⟩
  · rintro ⟨a,b,c,ha,hb,hc⟩
    exact ⟨b+c-a,a-c,a-b,by push_cast; linear_combination hb+hc-ha,
      by push_cast; linear_combination ha-hc,by push_cast; linear_combination ha-hb⟩

def exponent (N k h c : ℤ) := max 0 (max (h-2*k) (max (-h) (2*h-N+c)))

theorem valuations (p : ℕ) [Fact p.Prime] (n t h : ℚ) (hn : n ≠ 0) (ht : t ≠ 0)
    (hh : h ≠ 0) :
    padicValRat p (t^2/h) = 2*padicValRat p t-padicValRat p h ∧
    padicValRat p (n/(3*h^2))=padicValRat p n-padicValRat p 3-2*padicValRat p h := by
  constructor
  · simp [padicValRat.div (pow_ne_zero _ ht) hh, padicValRat.pow]
  · rw [padicValRat.div hn (mul_ne_zero (by norm_num) (pow_ne_zero _ hh)),
      padicValRat.mul (by norm_num) (pow_ne_zero _ hh),padicValRat.pow]; push_cast; ring

theorem odd_rows {N k : ℤ} (hn : 0 ≤ N) :
    (N < 3*k → exponent N k (N-2*k) 0=max 0 (2*k-N)) ∧
    (N > 3*k → exponent N k (4*k-N) 0=max 0 (N-4*k)) ∧
    (∀ l : ℤ, 0 ≤ l → N=3*k → exponent N k (k+l) 0=max 0 (2*l-k)) := by
  unfold exponent; exact ⟨by omega,by omega,by intros; omega⟩

theorem two_rows {N k : ℤ} (hn : 0 ≤ N) :
    (N < 3*k → exponent N k (N-2*k-1) 0=max 0 (2*k+1-N)) ∧
    (N > 3*k → exponent N k (4*k-N-1) 0=max 0 (N+1-4*k)) ∧
    (N=3*k → exponent N k (k+1) 0=max 0 (2-k)) := by
  unfold exponent; exact ⟨by omega,by omega,by omega⟩

theorem three_rows {N k : ℤ} (hn : 0 ≤ N) :
    (N ≤ 3*k → exponent N k (N-2*k-1) 1=max 0 (2*k+1-N)) ∧
    (N ≥ 3*k+1 → exponent N k (4*k-N) 1=max 0 (N-4*k)) := by
  unfold exponent; exact ⟨by omega,by omega⟩

theorem two_units (a b : ZMod 8) (ha : 4*a≠0) (hb : 4*b≠0) :
    a^2+3*b^6=4 := by decide +revert +kernel

theorem seven_units (a b : ZMod 7) (hb : b≠0) :
    a^2+3*b^6=0 ↔ a=2 ∨ a= -2 := by decide +revert +kernel

theorem three_values (a : ℚ) (ha : a≠0) :
    3^2/H (3*a) 3=162*a/(a^2+243) ∧ H (3*a) 3=(a^2+243)/(18*a) ∧
    (3*a)/(3*(H (3*a) 3)^2)=324*a^3/(a^2+243)^2 := by
  have hd : a^2+243≠0 := by positivity
  unfold H
  exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

theorem exact_ratio {D A B C : ℤ} (hD : D≠0) (hBC : IsCoprime B C) (L : ℤ) :
    Clears L ((A:ℚ)/D) ((B:ℚ)/D) ((C:ℚ)/D) ↔ D ∣ L := by
  have hD' : (D:ℚ)≠0 := by exact_mod_cast hD
  constructor
  · rintro ⟨_,y,z,_,hy,hz⟩
    obtain ⟨s,t,h⟩ := hBC
    have ey : L*B=y*D := by exact_mod_cast (by field_simp at hy; linear_combination hy : (L:ℚ)*B=y*D)
    have ez : L*C=z*D := by exact_mod_cast (by field_simp at hz; linear_combination hz : (L:ℚ)*C=z*D)
    exact ⟨s*y+t*z,by linear_combination s*ey+t*ez-L*h⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j*A,j*B,j*C,by push_cast; field_simp,
      by push_cast; field_simp,by push_cast; field_simp⟩

private theorem coprime_D (a : ℤ) (h3 : ¬ 3 ∣ a) :
    IsCoprime (a^2+243) a ∧ IsCoprime (a^2+243) 3 := by
  have p : Prime (3:ℤ) := by norm_num
  have co := p.coprime_iff_not_dvd.mpr h3
  constructor
  · rw [show a^2+243=(3:ℤ)^5+a*a by ring]
    exact (co.pow_left (m:=5)).add_mul_left_left a
  · rw [show a^2+243=a^2+3*81 by ring]
    exact (co.symm.pow_left (m:=2)).add_mul_left_left 81

theorem exact_even (a : ℤ) (h2 : Even a) (h3 : ¬ 3 ∣ a) (L : ℤ) :
    Clears L (3^2/H (3*(a:ℚ)) 3) (H (3*(a:ℚ)) 3) ((3*(a:ℚ))/(3*(H (3*(a:ℚ)) 3)^2))
      ↔ 18*a*(a^2+243)^2 ∣ L := by
  let D := a^2+243
  have ha : a≠0 := by rintro rfl; simp at h3
  have ha' : (a:ℚ)≠0 := by exact_mod_cast ha
  have hD : D≠0 := by dsimp [D]; positivity
  have hD' : (D:ℚ)≠0 := by exact_mod_cast hD
  obtain ⟨ca,c3⟩ := coprime_D a h3
  have c2 : IsCoprime D 2 := by
    apply Int.isCoprime_two_right.mpr
    obtain ⟨j,hj⟩ := h2
    exact ⟨2*j^2+121,by dsimp [D]; rw [hj]; ring⟩
  have cof : IsCoprime (D^3) (5832*a^4) := by
    have h : IsCoprime D (2^3*3^6*a^4) :=
      ((c2.pow_right (n:=3)).mul_right (c3.pow_right (n:=6))).mul_right (ca.pow_right (n:=4))
    convert h.pow_left (m:=3) using 1; norm_num
  obtain ⟨hS,hH,hJ⟩ := three_values (a:ℚ) ha'
  rw [hS,hJ,hH]
  convert exact_ratio (D:=18*a*D^2) (A:=2916*a^2*D) (B:=D^3) (C:=5832*a^4)
    (by exact mul_ne_zero (mul_ne_zero (by decide) ha) (pow_ne_zero _ hD)) cof L using 2 <;>
    dsimp [D] at * <;> push_cast at * <;> field_simp <;> ring

theorem exact_odd {a d : ℤ} (h2 : Odd a) (h3 : ¬ 3 ∣ a) (he : a^2+243=4*d) (L : ℤ) :
    Clears L (3^2/H (3*(a:ℚ)) 3) (H (3*(a:ℚ)) 3) ((3*(a:ℚ))/(3*(H (3*(a:ℚ)) 3)^2))
      ↔ 36*a*d^2 ∣ L := by
  have ha : a≠0 := by rintro rfl; simp at h3
  have ha' : (a:ℚ)≠0 := by exact_mod_cast ha
  have hd : 0 < d := by nlinarith [sq_nonneg a]
  have hd' : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
  have hde : d ∣ a^2+243 := ⟨4,by linear_combination he⟩
  obtain ⟨ca,c3⟩ := coprime_D a h3
  have ca' := ca.of_isCoprime_of_dvd_left hde
  have c3' := c3.of_isCoprime_of_dvd_left hde
  have ctl : IsCoprime (2:ℤ) 3 := by norm_num [Int.isCoprime_iff_nat_coprime]
  have coa : IsCoprime 2 a := Int.isCoprime_two_left.mpr h2
  have cof : IsCoprime (8*d^3) (729*a^4) := by
    have h := (((ctl.pow_right (n:=6)).mul_right (coa.pow_right (n:=4))).pow_left (m:=3)).mul_left
      (((c3'.pow_right (n:=6)).mul_right (ca'.pow_right (n:=4))).pow_left (m:=3))
    convert h using 1 <;> norm_num
  obtain ⟨hS,hH,hJ⟩ := three_values (a:ℚ) ha'
  have he' : (a:ℚ)^2+243=4*d := by exact_mod_cast he
  rw [hS,hJ,hH,he']
  convert exact_ratio (D:=36*a*d^2) (A:=1458*a^2*d) (B:=8*d^3) (C:=729*a^4)
    (by exact mul_ne_zero (mul_ne_zero (by decide) ha) (pow_ne_zero _ hd.ne')) cof L using 2 <;>
    push_cast <;> field_simp <;> ring

def commonDen (x y z : ℚ) : ℕ := x.den.lcm (y.den.lcm z.den)

theorem den_factor (p : ℕ) [hp : Fact p.Prime] (q : ℚ) :
    (q.den.factorization p : ℤ) = max 0 (-padicValRat p q) := by
  rw [Nat.factorization_def _ hp.out, padicValRat_def, padicValInt]
  by_cases h : p ∣ q.den
  · have h' : ¬p ∣ q.num.natAbs := by
      intro hn
      exact hp.out.not_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd hn h)
    rw [padicValNat.eq_zero_of_not_dvd h']; omega
  · rw [padicValNat.eq_zero_of_not_dvd h]; omega

theorem common_exponent (p : ℕ) [hp : Fact p.Prime] (n t h : ℚ)
    (hn : n≠0) (ht : t≠0) (hh : h≠0) :
    ((commonDen (t^2/h) h (n/(3*h^2))).factorization p : ℤ) =
      exponent (padicValRat p n) (padicValRat p t) (padicValRat p h) (padicValRat p 3) := by
  let x:=t^2/h
  let z:=n/(3*h^2)
  change ((x.den.lcm (h.den.lcm z.den)).factorization p:ℤ) = _
  rw [Nat.factorization_lcm x.den_nz (Nat.lcm_ne_zero h.den_nz z.den_nz),
      Nat.factorization_lcm h.den_nz z.den_nz]
  change ((max (x.den.factorization p) (max (h.den.factorization p) (z.den.factorization p)) : ℕ):ℤ)=_
  push_cast
  rw [den_factor p x,den_factor p h,den_factor p z]
  dsimp [x,z,exponent]
  obtain ⟨hx,hz⟩:=valuations p n t h hn ht hh
  rw [hx,hz]; omega

theorem first_power_obstruction (p : ℕ) [Fact p.Prime] (n t : ℚ)
    (hn : n≠0) (ht : t≠0) (hv : padicValRat p n=1)
    (h3 : padicValRat p 3=0) (h6 : padicValRat p 6=0) :
    Odd ((commonDen (t^2/H n t) (H n t) (n/(3*(H n t)^2))).factorization p : ℤ) := by
  have nz : n^2+3*t^6≠0 := by positivity
  have hh : H n t≠0 := div_ne_zero nz (mul_ne_zero (mul_ne_zero (by norm_num) hn) (pow_ne_zero _ ht))
  let k:=padicValRat p t
  have a2 : padicValRat p (n^2)=2 := by simp [padicValRat.pow,hv]
  have a6 : padicValRat p (3*t^6)=6*k := by rw [padicValRat.mul (by norm_num) (pow_ne_zero _ ht),h3,padicValRat.pow]; simp [k]
  have hne : padicValRat p (n^2)≠padicValRat p (3*t^6) := by rw [a2,a6]; omega
  have amin := padicValRat.add_eq_min nz (pow_ne_zero 2 hn) (mul_ne_zero (by norm_num) (pow_ne_zero _ ht)) hne
  have hH : padicValRat p (H n t)= min 2 (6*k)-1-2*k := by
    unfold H
    rw [padicValRat.div nz (mul_ne_zero (mul_ne_zero (by norm_num) hn) (pow_ne_zero _ ht)),
        amin,a2,a6,padicValRat.mul (mul_ne_zero (by norm_num) hn) (pow_ne_zero _ ht),
        padicValRat.mul (by norm_num) hn,h6,hv,padicValRat.pow]
    dsimp [k]; ring
  rw [common_exponent p n t _ hn ht hh,hv,hH,h3]
  change Odd (exponent 1 k (min 2 (6*k)-1-2*k) 0)
  unfold exponent Odd
  by_cases hk : k ≤ 0
  · exact ⟨-2*k,by omega⟩
  · exact ⟨k-1,by omega⟩

theorem commonDen_transform (x y z : ℚ) :
    commonDen x y z = commonDen (x+y+z) (x+y) (x+z) := by
  have hd (a b c : ℚ) (D : ℕ) : commonDen a b c ∣ D ↔
      a.den ∣ D ∧ b.den ∣ D ∧ c.den ∣ D := by simp [commonDen,Nat.lcm_dvd_iff]
  have add {a b : ℚ} {D : ℕ} (ha : a.den ∣ D) (hb : b.den ∣ D) :
      (a+b).den ∣ D := (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd ha hb)
  have sub {a b : ℚ} {D : ℕ} (ha : a.den ∣ D) (hb : b.den ∣ D) :
      (a-b).den ∣ D := (Rat.sub_den_dvd_lcm a b).trans (Nat.lcm_dvd ha hb)
  apply Nat.dvd_antisymm
  · obtain ⟨hS,hH,hJ⟩:=(hd (x+y+z) (x+y) (x+z) _).mp (dvd_refl _)
    apply (hd x y z _).mpr
    have ex : (x+y)+(x+z)-(x+y+z)=x := by ring
    have ey : x+y+z-(x+z)=y := by ring
    have ez : x+y+z-(x+y)=z := by ring
    simpa only [ex,ey,ez] using And.intro (sub (add hH hJ) hS) (And.intro (sub hS hJ) (sub hS hH))
  · obtain ⟨hx,hy,hz⟩:=(hd x y z _).mp (dvd_refl _)
    exact (hd _ _ _ _).mpr ⟨add (add hx hy) hz,add hx hy,add hx hz⟩

def reducedDen (n t : ℚ) : ℕ :=
  let r:=n/t^3
  commonDen (t*first r) (t*middle r) (t*third r)

theorem reducedDen_normalize (n t : ℚ) (hn : n≠0) (ht : t≠0) :
    reducedDen n t = commonDen (t^2/H n t) (H n t) (n/(3*(H n t)^2)) := by
  unfold reducedDen
  rw [commonDen_transform]
  obtain ⟨hS,hH,hJ⟩:=normalize n t hn ht
  simpa only [mul_add] using congrArg₂ (fun s h : ℚ => commonDen s h (t*first (n/t^3)+t*third (n/t^3))) hS hH |>.trans
    (congrArg (commonDen (t^2/H n t) (H n t)) (by simpa only [mul_add] using hJ))

theorem original_first_power (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (n t : ℚ)
    (hn : n≠0) (ht : t≠0) (hv : padicValRat p n=1) :
    Odd ((reducedDen n t).factorization p : ℤ) := by
  rw [reducedDen_normalize n t hn ht]
  have h2 : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h3 : ¬p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h6 : ¬p ∣ 6 := by simpa using (hp.out.not_dvd_mul h2 h3)
  apply first_power_obstruction p n t hn ht hv
  · change padicValRat p (3:ℕ)=0
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd h3]; rfl
  · change padicValRat p (6:ℕ)=0
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd h6]; rfl

theorem no_square_at_first_power (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (n t : ℚ)
    (hn : n≠0) (ht : t≠0) (hv : padicValRat p n=1) :
    ¬ ∃ d : ℕ, reducedDen n t=d^2 := by
  rintro ⟨d,hd⟩
  obtain ⟨k,hk⟩ := original_first_power p hp5 n t hn ht hv
  rw [hd,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hk
  push_cast at hk
  omega

theorem scaled_cubes (n t : ℚ) (hn : n≠0) (ht : t≠0) :
    let r:=n/t^3
    (t*first r)^3+(t*middle r)^3+(t*third r)^3 = n := by
  have sum (r : ℚ) (hr : r≠0) : (first r)^3+(middle r)^3+(third r)^3=r := by
    have hd : r^2+3≠0 := by positivity
    unfold first middle third
    field_simp
    ring
  dsimp only
  calc
    _=t^3*((first (n/t^3))^3+(middle (n/t^3))^3+(third (n/t^3))^3) := by ring
    _=n := by rw [sum _ (div_ne_zero hn (pow_ne_zero _ ht))]; field_simp

theorem positive_seed :
    first (3/5) = 269/2940 ∧ middle (3/5) = 165/196 ∧ third (3/5) = 29/210 := by
  norm_num [first,middle,third]

#print axioms positive_seed
#print axioms scaled_cubes
#print axioms no_square_at_first_power
#print axioms commonDen_transform
#print axioms reducedDen_normalize
#print axioms original_first_power
#print axioms den_factor
#print axioms common_exponent
#print axioms first_power_obstruction
#print axioms exact_ratio
#print axioms exact_even
#print axioms exact_odd
#print axioms source
#print axioms normalize
#print axioms unimodular
#print axioms valuations
#print axioms odd_rows
#print axioms two_rows
#print axioms three_rows
#print axioms two_units
#print axioms seven_units
#print axioms three_values
end ThreeCubesResearch.RyleySquareDenominator

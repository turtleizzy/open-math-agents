import Dec29ICNLinear

/-! The exponent rises in an arithmetic progression of depths.
The ring element 1+φ, φ²=φ+1, represents the two-by-two coefficient update. -/
namespace ThreeCubesResearch.ICN
open QuadraticAlgebra

abbrev Gold := QuadraticAlgebra ℤ 1 1

def tau : Gold := ⟨1,1⟩
def expN (j : ℕ) := (tau^j).re.toNat
def expH (j : ℕ) := (tau^j).im.toNat

theorem tau_step (j : ℕ) : (tau^(j+1)).re=(tau^j).re+(tau^j).im ∧
    (tau^(j+1)).im=(tau^j).re+2*(tau^j).im := by
  rw [pow_succ]
  simp [tau]
  ring

theorem tau_growth (j : ℕ) : 1 ≤ (tau^j).re ∧ (j:ℤ) ≤ (tau^j).im := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [(tau_step j).1,(tau_step j).2]
    omega

theorem cast_expN (j : ℕ) : (expN j:ℤ)=(tau^j).re :=
  Int.toNat_of_nonneg (by have := tau_growth j;omega)

theorem cast_expH (j : ℕ) : (expH j:ℤ)=(tau^j).im :=
  Int.toNat_of_nonneg (by have := tau_growth j;omega)

theorem exponent_step (j : ℕ) : expN (j+1)=expN j+expH j ∧
    expH (j+1)=expN j+2*expH j := by
  constructor
  · apply Int.ofNat_inj.mp
    rw [Nat.cast_add,cast_expN,cast_expN,cast_expH,(tau_step j).1]
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,cast_expH,cast_expN,cast_expH,(tau_step j).2]

theorem expN_mono : Monotone expN := monotone_nat_of_le_succ
  (fun j => by rw [(exponent_step j).1];omega)

theorem tau_norm (j : ℕ) : (tau^j).norm=1 := by
  rw [map_pow,show tau.norm=1 by norm_num [tau,norm_def],one_pow]

theorem scalar_mul_re (z : Gold) (m i : ℕ) : ((m:Gold)^i*z).re=(m:ℤ)^i*z.re := by
  rw [←Nat.cast_pow,re_mul,re_natCast,im_natCast,Nat.cast_pow]
  ring

theorem scalar_mul_im (z : Gold) (m i : ℕ) : ((m:Gold)^i*z).im=(m:ℤ)^i*z.im := by
  rw [←Nat.cast_pow,im_mul,re_natCast,im_natCast,Nat.cast_pow]
  ring

structure Fibre (r L a : ℕ) (w : Gold) : Prop where
  prime : r.Prime
  big : 3<r
  pos : 1≤a
  power : tau^L = 1+(r:Gold)^(a+1)*w
  exactOrder : ¬ ((r:ℤ)∣w.re ∧ (r:ℤ)∣w.im)
  period : ∀ j, expN (2+L*j) ≡ 2 [MOD r-1]

variable {r L a i : ℕ} {w : Gold}

theorem Fibre.trace (v : Fibre r L a w) : (r:ℤ)∣2*w.re+w.im := by
  have j := tau_norm L
  rw [v.power,norm_def,re_add,im_add,re_one,im_one,scalar_mul_re,scalar_mul_im] at j
  have e : 2*w.re+w.im= -(r:ℤ)^(a+1)*(w.re^2+w.re*w.im-w.im^2) := by
    have r0 : (r:ℤ)≠0 := by have := v.big;omega
    apply mul_left_cancel₀ (pow_ne_zero (a+1) r0)
    linear_combination j
  rw [e]
  exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_pow_self _ (by omega))) _

theorem Fibre.derivative (v : Fibre r L a w) : ¬(r:ℤ)∣(tau^2*w).re := by
  intro d
  have j : (tau^2*w).re=2*w.re+3*w.im := by norm_num [pow_two,tau]
  rw [j] at d
  obtain ⟨p,hp⟩ := v.trace
  obtain ⟨q,hq⟩ := d
  have v4 : (r:ℤ)∣2^2*w.re := ⟨3*p-q, by linear_combination 3*hp-hq⟩
  have c : IsCoprime (r:ℤ) 2 := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact v.prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (by decide) (by norm_num;have := v.big;omega))
  have h := (c.pow_right (n:=2)).dvd_of_dvd_mul_left v4
  exact v.exactOrder ⟨h,by obtain ⟨k,hk⟩ := h;exact ⟨p-2*k, by linear_combination hp-2*hk⟩⟩

theorem Fibre.diff (v : Fibre r L a w) (i t u : ℕ) :
    ∃ y : ℤ, (expN (2+L*(t+r^i*u)):ℤ) - expN (2+L*t)=
       (r:ℤ)^(a+1+i)*(u*(tau^2*w).re+r*y) := by
  obtain ⟨z,hz⟩ := shift_power r (a+1) (by have := v.pos;omega) w (tau^2) i t u
  refine ⟨z.re,?_⟩
  rw [cast_expN,cast_expN,pow_add,pow_add tau 2,pow_mul tau L,pow_mul tau L,v.power]
  have d := congrArg QuadraticAlgebra.re hz
  rw [re_sub,scalar_mul_re,show (u:Gold)*tau^2*w=(u:Gold)*(tau^2*w) by ring,
    re_add,re_mul (u:Gold),re_mul (r:Gold),re_natCast,re_natCast,im_natCast,im_natCast] at d
  simpa using d

theorem Fibre.step (v : Fibre r L a w) (i t u : ℕ) :
    ∃ j : ℕ, expN (2+L*(t+r^i*u)) =
      expN (2+L*t)+r^(a+i)*(r*(r-1))*j ∧
      (r:ℤ)∣(j:ℤ)+u*(tau^2*w).re := by
  obtain ⟨y,h⟩ := v.diff i t u
  let m : ℤ := u*(tau^2*w).re+r*y
  have b := v.big
  have cm : IsCoprime ((r-1:ℕ):ℤ) (r:ℤ) := ⟨-1,1,by omega⟩
  have eq := (v.period t).trans (v.period (t+r^i*u)).symm
  have d := Nat.modEq_iff_dvd.mp eq
  rw [h] at d
  obtain ⟨j,hj⟩ := (cm.pow_right (n:=a+1+i)).dvd_of_dvd_mul_left d
  change m=((r-1:ℕ):ℤ)*j at hj
  have z : 0≤j := by
    have lt := expN_mono (show 2+L*t ≤ 2+L*(t+r^i*u) by gcongr;omega)
    have mm : 0 ≤ m := nonneg_of_mul_nonneg_right
      (by unfold m;rw [←h];omega : 0≤(r:ℤ)^(a+1+i)*m) (by positivity)
    exact nonneg_of_mul_nonneg_right (by rw [←hj];exact mm) (by omega : 0<((r-1:ℕ):ℤ))
  refine ⟨j.toNat,?_,?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg z]
    change _ = (r:ℤ)^(a+1+i)*m at h
    rw [hj,show a+1+i=a+i+1 by omega,pow_succ] at h
    linear_combination h
  rw [Int.toNat_of_nonneg z]
  rw [Nat.cast_sub (by omega : 1≤r),Nat.cast_one] at hj
  refine ⟨j-y,?_⟩
  unfold m at hj
  linear_combination hj

#print axioms Fibre.derivative
#print axioms Fibre.step
end ThreeCubesResearch.ICN

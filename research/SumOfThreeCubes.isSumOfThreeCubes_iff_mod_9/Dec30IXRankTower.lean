import Dec30IXRankJet

/-! An integral polynomial composition with an extra cube factor of degree sixty. -/
namespace ThreeCubesResearch.IX.Rank

def δ {F : Type*} [CommRing F] (s : F) :=
  117649*s^9 - 2268945*s^8 + 26362980*s^7 - 204980916*s^6 +
  1203816222*s^5 - 5379543918*s^4 + 18943148820*s^3 -
  51047983620*s^2 + 105766807257*s - 149927043529

def h0 (n w : ℤ) := 1+S n w * δ (S n (72*w))

def w0 (a : ℤ) := 63*91^2*a
def s0 (n a : ℤ) := S n (72*w0 a)
def N (n a : ℤ) := num (s0 n a) (h0 n (w0 a))
def T (n a : ℤ) := 63*a*N n a

theorem h0_res (n w : ℤ) :
    res (S n (72*w)) = 72^6*h0 n w := by
  have e (s : ℤ) : res s = 72^6+s*δ s := by
    unfold res δ
    ring
  rw [e]
  unfold h0
  rw [show S n (72*w) = 72^6*S n w by unfold S;ring]
  ring

private theorem T_num (n a : ℤ) :
    72*91^2*T n a = 72*w0 a*num (s0 n a) (h0 n (w0 a)) := by
  unfold T N w0
  ring


private theorem jet_moved {F : Type*} [CommRing F] (n t t' h : F)
    (hw : IsUnit (72*91^2 : F)) (hh : h^3=0)
    (he : 72*91^2*t' = t*num (S n t) h)
    (hf : res (S n t) = 72^6*h) :
    res (S n t') = 0 := by
  obtain ⟨k,hk⟩ : 72*91^2 ∣ num (S n t) h := hw.dvd
  have et : t'=t*k := by
    apply hw.mul_left_cancel
    rw [he,hk]
    ring
  rw [et,show S n (t*k)=S n t*k^6 by unfold S;ring]
  exact jet_res (S n t) h k hw hh hk.symm hf


private theorem cast_jet {F : Type*} [CommRing F] (n a : ℤ)
    (hw : IsUnit (72*91^2 : F)) (hh : (h0 n (w0 a):F)^3=0) :
    ((res (S n (T n a)):ℤ):F)=0 := by
  have he : (72:F)*91^2*(T n a) =
      ((72*w0 a:ℤ):F)*num (S (n:F) ((72*w0 a:ℤ):F)) (h0 n (w0 a)) := by
    have ex := congrArg (Int.cast (R:=F)) (T_num n a)
    unfold s0 at ex
    unfold num C q S at ex ⊢
    push_cast at ex ⊢
    norm_num at ex ⊢
    exact ex
  have hf : res (S (n:F) ((72*w0 a:ℤ):F)) = 72^6*(h0 n (w0 a)) := by
    have ex := congrArg (Int.cast (R:=F)) (h0_res n (w0 a))
    unfold res S at ex ⊢
    push_cast at ex ⊢
    norm_num at ex ⊢
    exact ex
  have hx := jet_moved (n:F) ((72*w0 a:ℤ):F) (T n a) (h0 n (w0 a)) hw hh he hf
  unfold res S at hx ⊢
  push_cast
  exact hx

theorem tower (n a P : ℤ) (hp : P ∣ h0 n (w0 a))
    (hc : IsCoprime P (72*91^2)) :
    P^3 ∣ res (S n (T n a)) := by
  let F := ZMod (P^3).natAbs
  have hP : ((P^3:ℤ):F)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natAbs_dvd.mpr dvd_rfl)
  have hw : IsUnit (72*91^2:F) := by
    have hm := (hc.pow_left (m:=3)).map (Int.castRingHom F)
    simp only [Int.coe_castRingHom,hP] at hm
    have hh := hm.symm.isUnit_of_dvd (dvd_zero _)
    push_cast at hh
    norm_num
    exact hh
  have hh : ((h0 n (w0 a):ℤ):F)^3=0 := by
    obtain ⟨k,hk⟩ := hp
    rw [hk,←Int.cast_pow,mul_pow,Int.cast_mul,hP,zero_mul]
  apply Int.natAbs_dvd.mp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (P^3).natAbs).mp
  exact cast_jet n a hw hh

theorem tower_cubes (n a P G z : ℤ)
    (hp : P ∣ h0 n (w0 a)) (hc : IsCoprime P (72*91^2))
    (hd : IsCoprime ((1-S n (T n a))*P) 72)
    (hi : Input n (T n a) G z) :
    ((1-S n (T n a))*P)^3 ∣ n-z^3 :=
  cube_divisor hi dvd_rfl (tower n a P hp hc) hd

theorem tower_exponents (x : ℤ) :
    (x^157)^26=x^4082 ∧ (x^157)^6*x^60=x^1002 ∧
    (x^3)^4082=x^12246 ∧ (x^3)^1002*x=x^3007 ∧ (x^12246)^3=(x^3007)^3*x^27717 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

#print axioms h0_res
#print axioms tower
#print axioms tower_cubes
#print axioms tower_exponents

end ThreeCubesResearch.IX.Rank

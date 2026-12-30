import Dec30IXRankTower
import Dec30IXRankTwo

/-! The integer parameter branches and their two-adic switch. -/
namespace ThreeCubesResearch.IX.Rank

private theorem h0_odd {n a : ℤ} (ha : Even a) : Odd (h0 n (w0 a)) := by
  obtain ⟨b,hb⟩ := ha
  have hu : Even (w0 a) := ⟨w0 b,by rw [hb]; unfold w0; ring⟩
  unfold h0
  generalize δ (S n (72*w0 a)) = d
  obtain ⟨c,hc⟩ := hu
  rw [hc]
  unfold S
  exact ⟨-27*n^2*32*c^6*d,by ring⟩

private theorem s0_even (n a : ℤ) : Even (s0 n a) := by
  refine ⟨-27*n^2*36*72^5*(w0 a)^6, ?_⟩
  unfold s0 S
  ring

private theorem num_odd {s h : ℤ} (hs : Even s) (hh : Odd h) :
    Odd (num s h) := by
  obtain ⟨w,rfl⟩ := hs
  obtain ⟨v,rfl⟩ := hh
  have ho : Odd (1-(w+w)) := ⟨-w,by ring⟩
  have hq : Odd (q (w+w)) := ⟨14*w^2-26*w+45,by unfold q; ring⟩
  have ht : Odd (7*91*(1-(w+w))^3) :=
    (show Odd (7*91:ℤ) from ⟨318,by norm_num⟩).mul ho.pow
  have he : Even (12*(w+w)*q (w+w)) := ⟨6*(w+w)*q (w+w),by ring⟩
  have h12 : Even (12*91:ℤ) := ⟨546,by norm_num⟩
  have hh' : Odd (2*v+1) := ⟨v,rfl⟩
  have hc : Odd (C (w+w) (2*v+1)) := h12.add_odd (hh'.mul (ht.add_even he))
  have hw : Even (72*91^2:ℤ) := ⟨36*91^2,by norm_num⟩
  exact hw.add_odd (((ho.mul hq).mul hh').mul hc)

private theorem h0_four {n a : ℤ} (hn : Odd n) (ha : Odd a) :
    ∃ P : ℤ, h0 n (w0 a)=4*P ∧ Odd P := by
  obtain ⟨u,rfl⟩ := hn
  obtain ⟨v,hv⟩ := (show Odd (63*91^2:ℤ) from ⟨260851,by norm_num⟩).mul ha
  change w0 a=2*v+1 at hv
  rw [hv]
  have h : (8:ℤ) ∣ h0 (2*u+1) (2*v+1)-4 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    unfold h0 δ S
    push_cast
    rw [show (72:ZMod 8) = 0 by decide]
    simp only [zero_mul,zero_pow (by decide : 6 ≠ 0), mul_zero,
      zero_pow (by decide : 9 ≠ 0), zero_pow (by decide : 8 ≠ 0),
      zero_pow (by decide : 7 ≠ 0), zero_pow (by decide : 5 ≠ 0),
      zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero]
    exact (show ∀ x y : ZMod 8, 1 + -27*(2*x+1)^2*(2*y+1)^6*(0-149927043529)-4=0
      by decide +kernel) _ _
  obtain ⟨P,hP⟩ := h
  exact ⟨2*P+1,by omega,⟨P,rfl⟩⟩

private theorem num_eight {s h : ℤ} (hh : 4 ∣ h) :
    ∃ b : ℤ, num s h=8*b ∧ Odd b := by
  obtain ⟨v,rfl⟩ := hh
  have hc : (4:ℤ) ∣ C s (4*v) :=
    ⟨3*91+v*(7*91*(1-s)^3+12*s*q s), by unfold C;ring⟩
  obtain ⟨k,hk⟩ := hc
  let r := (1-s)*q s*v*k
  refine ⟨9*91^2+2*r,?_, ⟨37264+r, by ring⟩⟩
  unfold num r
  rw [hk]
  ring

private theorem coprimeP {n a P : ℤ}
    (hh : P ∣ h0 n (w0 a)) (ho : Odd P) :
    IsCoprime P (72*91^2*n) := by
  have h2 : IsCoprime P 2 := by
    obtain ⟨w,rfl⟩ := ho
    exact ⟨1,-w,by ring⟩
  have h9 : IsCoprime P (9*91^2*n) := by
    refine IsCoprime.of_isCoprime_of_dvd_left ?_ hh
    refine ⟨1,27*n*7*a*(w0 a)^5*δ (S n (72*w0 a)), ?_⟩
    unfold h0
    generalize δ (S n (72*w0 a)) = d
    unfold S w0
    ring
  rw [show 72*91^2*n=2^3*(9*91^2*n) by ring]
  exact (h2.pow_right).mul_right h9

def D (n a : ℤ) := 1-S n (T n a)

private theorem coprimeD {n a : ℤ} (ht : 14 ∣ T n a) :
    IsCoprime (D n a) (42*n) := by
  obtain ⟨u,hu⟩ := ht
  refine ⟨1,-9*n*u*(T n a)^5, ?_⟩
  unfold D S
  rw [hu]
  ring

def Row (n a P G z : ℤ) : Prop :=
  Input n (T n a) G z ∧ 21 ∣ z ∧
    IsCoprime (D n a*P) (42*n) ∧ (D n a*P)^3 ∣ n-z^3

private theorem row_of_odd {n a P G z : ℤ}
    (ht : 14 ∣ T n a) (hp : P ∣ h0 n (w0 a)) (ho : Odd P)
    (hi : Input n (T n a) G z) (hz : 21 ∣ z) : Row n a P G z := by
  have hP := coprimeP hp ho
  have hc := (coprimeD ht).mul_left (hP.of_isCoprime_of_dvd_right
    (show 42*n ∣ 72*91^2*n from ⟨14196,by ring⟩))
  have h72 : IsCoprime (D n a*P) 72 :=
    (hc.pow_right (n:=3)).of_isCoprime_of_dvd_right (by
      exact ⟨1029*n^3,by ring⟩)
  refine ⟨hi,hz,hc, tower_cubes n a P G z hp ?_ h72 hi⟩
  exact hP.of_isCoprime_of_dvd_right (dvd_mul_right _ _)

theorem row_keep (n b : ℤ) :
    ∃ G z h : ℤ, Row n (16*b) (h0 n (w0 (16*b))) G z ∧ n-z^3=n*h ∧ Odd h := by
  have ht : T n (16*b) = 1008*(b*N n (16*b)) := by unfold T;ring
  obtain ⟨G,z,h,hi,hz,hn,ho⟩ := unchanged n (b*N n (16*b))
  rw [←ht] at hi
  have he : Even (16*b) := ⟨8*b,by ring⟩
  refine ⟨G,z,h, row_of_odd ?_ dvd_rfl (h0_odd he) hi hz,hn,ho⟩
  rw [ht]
  exact ⟨72*(b*N n (16*b)),by ring⟩

theorem row_odd {n b : ℤ} (hn : Odd n) (hb : Odd b) :
    ∃ P G z h : ℤ, h0 n (w0 b)=4*P ∧ Row n b P G z ∧ n-z^3=4*h ∧ Odd h := by
  obtain ⟨P,hP,hpo⟩ := h0_four hn hb
  obtain ⟨v,hv,hvo⟩ := num_eight (s:=s0 n b) (show 4 ∣ h0 n (w0 b) from ⟨P,hP⟩)
  have ht : T n b = 504*(b*v) := by unfold T N; rw [hv]; ring
  obtain ⟨G,z,h,hi,hz,hh,ho⟩ := odd_to_four_8 hn (hb.mul hvo)
  rw [←ht] at hi
  refine ⟨P,G,z,h,hP,row_of_odd ?_ ⟨4,by rw [hP];ring⟩ hpo hi hz,hh,ho⟩
  rw [ht]
  exact ⟨36*(b*v),by ring⟩

theorem row_four {n b : ℤ} (hn : Odd n) (hb : Odd b) :
    ∃ G z : ℤ, Row (4*n) (4*b) (h0 (4*n) (w0 (4*b))) G z ∧ Odd (4*n-z^3) := by
  have he : Even (4*b) := ⟨2*b,by ring⟩
  have hv : Odd (N (4*n) (4*b)) := num_odd (s0_even _ _) (h0_odd he)
  have ht : T (4*n) (4*b) = 252*(b*N (4*n) (4*b)) := by unfold T;ring
  obtain ⟨G,z,hi,hz,ho⟩ := four_to_odd hn (hb.mul hv)
  rw [←ht] at hi
  refine ⟨G,z,row_of_odd ?_ dvd_rfl (h0_odd he) hi hz,ho⟩
  rw [ht]
  exact ⟨18*(b*N (4*n) (4*b)),by ring⟩

#print axioms row_keep
#print axioms row_odd
#print axioms row_four

end ThreeCubesResearch.IX.Rank

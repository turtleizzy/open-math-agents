import Dec29ICNChordMod

/-! The three-adic scale of a rational conjugate-chord return.
All denominators here are cleared over the integers. -/
namespace ThreeCubesResearch.ICN.Chord
set_option maxHeartbeats 1300000

def K (n u v D d : ℤ) := n*D^3+u*v*(u+v)-d*D*Q u v

def Comparison (n u v D d G H A B : ℤ) : Prop :=
  2*G*K n u v D d = -3*H*B*D*Q u v ∧
  G*(Q u v-6*d^2*D^2) = 18*H*D^2*(H*A-d*B)

private theorem cancel9 {x y : ℤ} (hx : U x) (h : 9 ∣ x*y) : 9 ∣ y := by
  have hy (a : ℤ) (ha : 3 ∣ x*a) : 3 ∣ a :=
    ((show Prime (3:ℤ) by norm_num).dvd_mul.mp ha).resolve_left hx
  obtain ⟨t,rfl⟩ := hy y (dvd_trans (by norm_num : (3:ℤ) ∣ 9) h)
  rw [mul_left_comm] at h
  have ht := hy t (by omega)
  omega

private theorem small_K {n u v D : ℤ} (hn : Once n) (hu : 3 ∣ u) (hv : 3 ∣ v)
    (hD : U D) (d : ℤ) : Once (K n u v D d) := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨v,rfl⟩ := hv
  obtain ⟨n,hn,rfl⟩ := hn
  refine ⟨_,(hn.mul hD.cube).add3 (3*u*v*(u+v)-d*D*Q u v),?_⟩
  unfold K Q
  ring

private theorem large_K {n u v : ℤ} (hn : Once n) (hu : U u) (hv : U v) (hw : U (u+v))
    (hq : 3 ∣ Q u v) (D d : ℤ) : U (K n u v D d) := by
  obtain ⟨n,_,rfl⟩ := hn
  obtain ⟨q,hq⟩ := hq
  unfold K
  rw [hq,show 3*n*D^3+u*v*(u+v)-d*D*(3*q)=u*v*(u+v)+3*(n*D^3-d*D*q) by ring]
  exact ((hu.mul hv).mul hw).add3 _

private theorem nine_G {n u v D d G H A B : ℤ} (hn : Once n)
    (hp : U D ∨ U u ∨ U v) (hc : Comparison n u v D d G H A B) : 9 ∣ G := by
  obtain ⟨h₁,h₂⟩ := hc
  by_cases hg₀ : 9 ∣ G
  · exact hg₀
  have hq : 3 ∣ Q u v := by
    by_contra h
    have he : U (Q u v-6*d^2*D^2) := by
      rw [show 6*d^2*D^2=3*(2*d^2*D^2) by ring]
      exact U.sub3 h _
    have hg : 9 ∣ G := cancel9 he (by
      rw [mul_comm,h₂]
      exact ⟨2*H*D^2*(H*A-d*B),by ring⟩)
    exact hg₀ hg
  rcases norm_residue hq with ⟨hu,hv⟩|⟨hu,hv,hw,_⟩
  · have hD : U D := hp.resolve_right fun h => h.elim (· hu) (· hv)
    obtain ⟨k,hk,he⟩ := small_K hn hu hv hD d
    have hr : 9 ∣ Q u v := by
      obtain ⟨u,rfl⟩ := hu
      obtain ⟨v,rfl⟩ := hv
      exact ⟨Q u v,by unfold Q;ring⟩
    obtain ⟨q,hq'⟩ := hr
    rw [he,hq'] at h₁
    apply cancel9 ((show U 2 by unfold U;decide).mul hk)
    exact ⟨-H*B*D*q,by
      apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
      linear_combination h₁⟩
  · have hk := large_K hn hu hv hw hq D d
    apply cancel9 ((show U 2 by unfold U;decide).mul hk)
    obtain ⟨q,hq'⟩ := hq
    rw [hq'] at h₁
    exact ⟨-H*B*D*q,by linear_combination h₁⟩

private theorem eliminate {n u v D d G H A B : ℤ}
    (hc : Comparison n u v D d G H A B) (hH : H ≠ 0) (hD : D ≠ 0) :
    B*Q u v*(Q u v-6*d^2*D^2)+12*D*K n u v D d*(H*A-d*B)=0 := by
  obtain ⟨h₁,h₂⟩ := hc
  apply mul_left_cancel₀ (show (3:ℤ)*H*D ≠ 0 by exact mul_ne_zero (mul_ne_zero (by decide) hH) hD)
  rw [mul_zero]
  linear_combination (Q u v-6*d^2*D^2)*h₁-2*K n u v D d*h₂

private theorem force_aux {n u v D d B L : ℤ}
    (hn : Once n) (hp : U D ∨ U u ∨ U v) (hb : U B) (hl : U L)
    (he : B*Q u v*(Q u v-6*d^2*D^2)+12*D*K n u v D d*L=0) :
    Once D ∧ Once (Q u v) ∧ U (K n u v D d) := by
  have hq : 3 ∣ Q u v := by
    by_contra h
    apply (hb.mul (U.sq h))
    exact ⟨2*B*Q u v*d^2*D^2-4*D*K n u v D d*L,by linear_combination he⟩
  rcases norm_residue hq with ⟨hu,hv⟩|⟨hu,hv,hw,hq'⟩
  · have hD : U D := hp.resolve_right fun h => h.elim (· hu) (· hv)
    obtain ⟨k,hk,h⟩ := small_K hn hu hv hD d
    have hr : 9 ∣ Q u v := by
      obtain ⟨u,rfl⟩ := hu
      obtain ⟨v,rfl⟩ := hv
      exact ⟨Q u v,by unfold Q;ring⟩
    obtain ⟨q,hq'⟩ := hr
    rw [h,hq'] at he
    exfalso
    apply (((show U 4 by unfold U;decide).mul hD).mul hk).mul hl
    exact ⟨-B*q*(3*q-2*d^2*D^2),by
      apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by decide)
      linear_combination he⟩
  · have hk := large_K hn hu hv hw hq D d
    refine ⟨?_,hq',hk⟩
    obtain ⟨q,hq',h⟩ := hq'
    rw [h] at he
    have hD : 3 ∣ D := by
      by_contra hD
      apply (((show U 4 by unfold U;decide).mul (show U D from hD)).mul hk).mul hl
      exact ⟨-B*q*(q-2*d^2*D^2),by
        apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
        linear_combination he⟩
    obtain ⟨j,rfl⟩ := hD
    refine ⟨j,?_,rfl⟩
    intro hd
    obtain ⟨t,rfl⟩ := hd
    apply hb.mul hq'.sq
    exact ⟨54*B*q*d^2*t^2-4*t*K n u v (3*(3*t)) d*L,by
      apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by decide)
      linear_combination he⟩

theorem scale {x y z a b c u v D : ℤ}
    (hn : Once (F x y z)) (hp : U D ∨ U u ∨ U v) (hv : U a ∨ U b ∨ U c)
    (hD : D ≠ 0) (hH : b+c ≠ 0)
    (hc : Comparison (F x y z) u v D (y+z) (F a b c) (b+c)
      (J x y z a b c) (J a b c x y z)) :
    Once D ∧ Once (Q u v) ∧ U (K (F x y z) u v D (y+z)) ∧
      U (J a b c x y z) ∧ 3 ∣ J x y z a b c := by
  have hg := nine_G hn hp hc
  obtain ⟨ha,hb⟩ := residue_flags hn hg hv
  have hd := (same_residue hn).2.2.2
  have hl : U ((b+c)*J x y z a b c-(y+z)*J a b c x y z) := by
    obtain ⟨t,ht⟩ := ha
    rw [ht,show (b+c)*(3*t)-(y+z)*J a b c x y z =
      -((y+z)*J a b c x y z)+3*((b+c)*t) by ring]
    exact (hd.mul hb).neg.add3 _
  obtain ⟨h₁,h₂,h₃⟩ := force_aux hn hp hb hl (eliminate hc hH hD)
  exact ⟨h₁,h₂,h₃,hb,ha⟩

#print axioms scale
end ThreeCubesResearch.ICN.Chord

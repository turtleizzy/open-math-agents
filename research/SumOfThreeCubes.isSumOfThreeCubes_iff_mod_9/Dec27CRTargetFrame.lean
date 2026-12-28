import Dec27CRTargetInput

/-! The Dirichlet progression for a larger compatible modulus M. -/
namespace ThreeCubesResearch.CRSplit.Full
open Whole

variable {b h M : ℤ} {d : ℕ}

theorem Input.prime_extend (f : Input b d h) (nM : M≠0)
    (cM : IsCoprime (h^3-b) M) :
    ∃ p : ℕ, p.Prime ∧ ∃ u : ℤ, M∣u ∧ (h^3+8*b)∣u ∧
      0<u ∧ u<p ∧ h<p ∧ 3<p ∧ (p:ℤ)=h^3+3*h^2*u-b := by
  have hp := f.pos
  have bn := f.plan.nz
  have n0 : h^3+8*b≠0 := by
    have e := f.at_three
    unfold Int.ModEq at e
    omega
  let w := M*(h^3+8*b)
  let q := 3*h^2*w^2
  have nw : w≠0 := mul_ne_zero nM n0
  have q0 : 0<q := by unfold q;positivity
  have eq : (q.natAbs:ℤ)=q := by rw [Int.natCast_natAbs,abs_of_pos q0]
  have hc : IsCoprime (h^3-b) (q.natAbs:ℤ) := by
    rw [eq]
    exact (f.cop_three.mul_right f.cop_h.pow_right).mul_right
      (cM.mul_right f.cop_other).pow_right
  obtain ⟨p,gt,pp,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq (h^3+|b|+10).natAbs
    (by omega) hc
  rw [eq] at he
  obtain ⟨a,ha⟩ := he.symm.dvd
  let u := w^2*a
  have hh : (p:ℤ)=h^3+3*h^2*u-b := by unfold u;unfold q at ha;linear_combination ha
  have hn : h^3+|b|+10 < (p:ℤ) := by omega
  have hu : 0<u := by
    by_contra! bad
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h) bad,neg_le_abs b]
  have h3 : h≤h^3 := by
    nlinarith [mul_nonneg (show 0≤h-1 by omega) (show 0≤h*(h+1) by positivity)]
  have hab := abs_nonneg b
  have dw : w∣u := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  refine ⟨p,pp,u,dvd_trans (dvd_mul_right _ _) dw,dvd_trans (dvd_mul_left _ _) dw,
    hu,?_,by omega,by omega,hh⟩
  have hi : 1≤h^2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) hu.le,le_abs_self b]

theorem Input.frame_extend (f : Input b d h) (nM : M≠0) (sM : modulus b d∣M)
    (cM : IsCoprime (h^3-b) M) :
    ∃ H K B C D t z, Frame b d h H K B C D t z ∧
      K ≡ h*H [ZMOD M] ∧ IsCoprime (B*H) M := by
  obtain ⟨p,hp,u,mu,nu,up,ul,hl,gt,hh⟩ := f.prime_extend nM cM
  let H := (p:ℤ)
  let K := h*H+3*h^2*u^2
  have hk : K=h*H+3*h^2*u^2 := rfl
  have pos : 0<H := by unfold H;omega
  have ph := f.pos
  have kp : 0<K := by unfold K;positivity
  have hm : H ≡ h^3-b [ZMOD M] := by
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [show H-(h^3-b)=3*h^2*u by unfold H;linear_combination hh]
    exact dvd_mul_of_dvd_right mu _
  have he : H ≡ 1 [ZMOD 3] := (hm.of_dvd (dvd_trans (mod_three b d) sM)).trans f.at_three
  have km : K ≡ h*H [ZMOD M] := by
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [show K-h*H=3*h^2*u^2 by unfold K;ring]
    exact dvd_mul_of_dvd_right (dvd_pow mu (by decide)) _
  have kh : K ≡ h [ZMOD 3] := by
    simpa using (km.of_dvd (dvd_trans (mod_three b d) sM)).trans (he.mul_left h)
  have ke := ((kh.pow 3).sub_right b).trans f.at_three
  have hs : Split H := by
    intro q hq qd
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (by unfold H at qd;exact_mod_cast qd)
    unfold Int.ModEq H at he
    omega
  have cp (v : ℤ) (vp : 0<v) (vl : v<H) : IsCoprime H v := by
    unfold H at *
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hc : IsCoprime H K := by
    obtain ⟨x,y,e⟩ := (hs.three.mul_right ((cp h ph hl).pow_right (n:=2))).mul_right
      ((cp u up ul).pow_right (n:=2))
    exact ⟨x-h*y,y,by unfold K;linear_combination e⟩
  have cn := cp_congr hm cM
  have kb : IsCoprime K b := cp_congr (km.of_dvd (dvd_trans (mod_level b d) sM))
    (f.cop_b.mul_left (cn.of_isCoprime_of_dvd_right (dvd_trans (mod_level b d) sM)))
  have cb : IsCoprime (K^3-b*H^3) K := by
    obtain ⟨x,y,e⟩ := kb.mul_right (hc.symm.pow_right (n:=3))
    exact ⟨-y,x+y*K^2,by linear_combination e⟩
  have bp : 0<K^3-b*H^3 := by
    have hn : 0 < (H*(H+h^3-b))^2 + 3*(h*u*(h*H+2*K))^2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
    rw [←norm_identity hh hk] at hn
    change 0 < 4*(K^3-b*H^3) at hn
    omega
  have cs : IsCoprime (K^3-b*H^3) M := by
    have e : K^3-b*H^3 ≡ (h^3-b)*H^3 [ZMOD M] := by
      rw [sub_mul,←mul_pow]
      exact (km.pow 3).sub_right _
    exact cp_congr e (cM.mul_left cn.pow_left)
  have s : Seed b H K (K^3-b*H^3) :=
    ⟨pos,bp,rfl,he,ke,hc,cb,hs,split_seed nu hh hk hs he ke cb⟩
  obtain ⟨C,D,t,z,c⟩ := s.make_chart
  exact ⟨H,K,_,C,D,t,z,⟨f,c,km.of_dvd sM,(cs.mul_left cn).of_isCoprime_of_dvd_right sM⟩,
    km,cs.mul_left cn⟩

#print axioms Input.frame_extend
end ThreeCubesResearch.CRSplit.Full

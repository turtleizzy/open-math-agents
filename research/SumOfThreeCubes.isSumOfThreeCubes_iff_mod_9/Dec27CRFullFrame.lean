import Dec27CRFullSeed

/-! Combining the rational seed with its normalized quadratic progression. -/

namespace ThreeCubesResearch.CRSplit.Full
open Whole

structure Frame (b : ℤ) (d : ℕ) (h H K B C D t z : ℤ) : Prop where
  f : Input b d h
  c : Chart b H K B C D t z
  ratio : K ≡ h*H [ZMOD modulus b d]
  cop : IsCoprime (B*H) (modulus b d)

variable {b h H K B C D t z : ℤ} {d : ℕ}

theorem Frame.move (g : Frame b d h H K B C D t z) (r : ℤ) :
    Frame b d h H K B C D (t+D*r) (val D t z r) :=
  ⟨g.f,g.c.move r,g.ratio,g.cop⟩

theorem mod_three (b : ℤ) (d : ℕ) : (3:ℤ)∣modulus b d :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _

theorem mod_seven (b : ℤ) (d : ℕ) : (7:ℤ)∣modulus b d :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _

theorem mod_level (b : ℤ) (d : ℕ) : b∣modulus b d :=
  dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem mod_multi (b : ℤ) (d : ℕ) : (d:ℤ)∣modulus b d := dvd_mul_left _ _

theorem Input.frame (f : Input b d h) :
    ∃ H K B C D t z, Frame b d h H K B C D t z := by
  obtain ⟨p,hp,u,mu,nu,up,ul,hl,gt,hh⟩ := f.prime
  let H := (p:ℤ)
  let K := h*H+3*h^2*u^2
  have hk : K=h*H+3*h^2*u^2 := rfl
  have pos : 0<H := by unfold H;omega
  have ph := f.pos
  have kp : 0<K := by unfold K;positivity
  have hm : H ≡ h^3-b [ZMOD modulus b d] := by
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [show H-(h^3-b)=3*h^2*u by unfold H;linear_combination hh]
    exact dvd_mul_of_dvd_right mu _
  have he : H ≡ 1 [ZMOD 3] := (hm.of_dvd (mod_three b d)).trans f.at_three
  have km : K ≡ h*H [ZMOD modulus b d] := by
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [show K-h*H=3*h^2*u^2 by unfold K;ring]
    exact dvd_mul_of_dvd_right (dvd_pow mu (by decide)) _
  have kh : K ≡ h [ZMOD 3] := by
    simpa using (km.of_dvd (mod_three b d)).trans (he.mul_left h)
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
  have cn := cp_congr hm f.cop_mod
  have kb : IsCoprime K b := cp_congr (km.of_dvd (mod_level b d))
    (f.cop_b.mul_left (cn.of_isCoprime_of_dvd_right (mod_level b d)))
  have cb : IsCoprime (K^3-b*H^3) K := by
    obtain ⟨x,y,e⟩ := kb.mul_right (hc.symm.pow_right (n:=3))
    exact ⟨-y,x+y*K^2,by linear_combination e⟩
  have bp : 0<K^3-b*H^3 := by
    have hn : 0 < (H*(H+h^3-b))^2 + 3*(h*u*(h*H+2*K))^2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
    rw [←norm_identity hh hk] at hn
    change 0 < 4*(K^3-b*H^3) at hn
    omega
  have cs : IsCoprime (K^3-b*H^3) (modulus b d) := by
    have e : K^3-b*H^3 ≡ (h^3-b)*H^3 [ZMOD modulus b d] := by
      rw [sub_mul,←mul_pow]
      exact (km.pow 3).sub_right _
    exact cp_congr e (f.cop_mod.mul_left cn.pow_left)
  have s : Seed b H K (K^3-b*H^3) :=
    ⟨pos,bp,rfl,he,ke,hc,cb,hs,split_seed nu hh hk hs he ke cb⟩
  obtain ⟨C,D,t,z,c⟩ := s.make_chart
  exact ⟨H,K,_,C,D,t,z,f,c,km,cs.mul_left cn⟩

#print axioms Input.frame

end ThreeCubesResearch.CRSplit.Full

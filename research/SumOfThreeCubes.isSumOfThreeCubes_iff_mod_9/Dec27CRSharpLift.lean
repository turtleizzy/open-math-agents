import Dec27CRFull

/-! Lifting an arbitrary prescribed value of the cubic residual at
each marked prime, including all digits after the first zero. -/

namespace ThreeCubesResearch.CRSplit.Full
open Whole

variable {b h H K B C D t z R y : ℤ} {d p k : ℕ}

private theorem sharp_inverse (pp : p.Prime) (sp : p%3=1)
    (pb : ¬(p:ℤ)∣b) (ph : (p:ℤ)∣h) (py : (p:ℤ)∣y^3-b) (k : ℕ) :
    ∃ V : ℤ, 4*(h^3-b)*y ≡ h^4+8*b*h+3*V^2 [ZMOD (p:ℤ)^k] := by
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨h2,h3⟩ := prime_two_three pp (split_gt pp sp)
  have c3 : IsCoprime (p:ℤ) 3 := cp_cast pp (by simpa using h3)
  obtain ⟨j,hj⟩ := split_sqrt_prime pp sp
  obtain ⟨v,hv⟩ := solve_inverse (j:=j) c3 ph py (by simpa using hj.symm.dvd)
  have nv : (v:ZMod p)≠0 := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ph
    have hy := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr py
    have nb := cast_ne pb
    have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hv
    have ny : (y:ZMod p)≠0 := by
      intro e
      simp [e,nb] at hy
    have h4 : (4:ZMod p)≠0 := by rw [show (4:ZMod p)=2^2 by ring];exact pow_ne_zero 2 h2
    intro e
    simp [hh,e,h4,nb,ny] at he
  let L := 4*(h^3-b)*y-(h^4+8*b*h)
  have hv' : (p:ℤ)∣3*v^2-L := by
    rw [show 3*v^2-L=h^4+8*b*h+3*v^2-4*(h^3-b)*y by unfold L;ring]
    exact hv.dvd
  obtain ⟨V,_,hV⟩ := lift_three_square pp sp nv hv' k
  refine ⟨V,Int.modEq_iff_dvd.mpr ?_⟩
  rw [show h^4+8*b*h+3*V^2-4*(h^3-b)*y=3*V^2-L by unfold L;ring]
  exact dvd_trans (pow_dvd_pow _ (by omega : k≤k+1)) hV

theorem Frame.precise (g : Frame b d h H K B C D t z)
    (pp : p.Prime) (kp : 0<k) (kd : p^k∣d) (pR : (p:ℤ)∣R) :
    ∃ a : ℤ, ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] → val D t z r^3-b ≡ R [ZMOD (p:ℤ)^k] := by
  have pd : p∣d := dvd_trans (dvd_pow_self _ kp.ne') kd
  obtain ⟨sp,nb,x,hx⟩ := g.f.plan.good p pp pd
  have gt := split_gt pp sp
  obtain ⟨y,hy,ey⟩ := Whole.lift_cubic (m:=1) (a:=x) pp sp nb (by simpa using hx) pR k
  have py : (p:ℤ)∣y^3-b := ((hy.pow 3).sub_right b).dvd_iff.mpr hx
  have ph : (p:ℤ)∣h := dvd_trans (by exact_mod_cast pd : (p:ℤ)∣(d:ℤ)) g.f.atD
  obtain ⟨v,hv⟩ := sharp_inverse pp sp nb ph py k
  have kd' : (p:ℤ)^k∣(d:ℤ) := by exact_mod_cast kd
  obtain ⟨a,ha⟩ := g.hit pp (by omega) kp (dvd_trans kd' (mod_multi b d)) hv
  have eq : R ≡ y^3-b [ZMOD (p:ℤ)^k] :=
    Int.modEq_iff_dvd.mpr (dvd_trans (pow_dvd_pow _ (by omega : k≤k+1)) (by simpa using ey))
  exact ⟨a,fun r hr => (((ha r hr).pow 3).sub_right b).trans eq.symm⟩

#print axioms Frame.precise

end ThreeCubesResearch.CRSplit.Full

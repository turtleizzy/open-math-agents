import Dec27CRFullFrame

/-! Exact local control from a single inverse equation. -/

namespace ThreeCubesResearch.CRSplit.Full
open Whole

variable {b h H K B C D t z y v : ℤ} {d p k : ℕ}

theorem Frame.cp (g : Frame b d h H K B C D t z)
    (pp : p.Prime) (gt : 2<p) (pd : (p:ℤ)∣modulus b d) :
    IsCoprime (p:ℤ) D := by
  have h2 : (2:ZMod p)≠0 := by
    intro e
    have h : ((2:ℕ):ZMod p)=0 := by exact_mod_cast e
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff _ p).mp h)
    omega
  have c2 : IsCoprime (p:ℤ) 2 := cp_cast pp (by simpa using h2)
  have c4 : IsCoprime (p:ℤ) 4 := by simpa using c2.pow_right (n:=2)
  rw [g.c.de]
  exact c4.mul_right (g.cop.symm.of_isCoprime_of_dvd_left pd)

theorem Frame.recover (g : Frame b d h H K B C D t z)
    {q : ℤ} (qd : q∣modulus b d) (cp : IsCoprime q D)
    (goal : 4*(h^3-b)*y ≡ h^4+8*b*h+3*v^2 [ZMOD q])
    (ht : t ≡ H^2*v [ZMOD q]) : z ≡ y [ZMOD q] := by
  have hk := g.ratio.of_dvd qd
  have hb : B ≡ (h^3-b)*H^3 [ZMOD q] := by
    rw [g.c.s.e,sub_mul,←mul_pow]
    exact (hk.pow 3).sub_right _
  have hd : D*y ≡ H^4*(4*(h^3-b)*y) [ZMOD q] := by
    rw [g.c.de,show H^4*(4*(h^3-b)*y)=4*((h^3-b)*H^3*H)*y by ring]
    exact ((hb.mul_right H).mul_left 4).mul_right y
  have hc : D*z ≡ H^4*(h^4+8*b*h+3*v^2) [ZMOD q] := by
    rw [g.c.e,g.c.ce,show H^4*(h^4+8*b*h+3*v^2)=
      (h*H)^4+8*b*(h*H)*H^3+3*(H^2*v)^2 by ring]
    exact ((hk.pow 4).add ((hk.mul_left (8*b)).mul_right (H^3))).add ((ht.pow 2).mul_left 3)
  have e := hc.trans ((goal.mul_left (H^4)).symm.trans hd.symm)
  apply Int.modEq_iff_dvd.mpr
  apply cp.dvd_of_dvd_mul_left
  rw [mul_sub]
  exact e.dvd

/-- At any odd prime power in the prescribed modulus, hit the chosen
cube base y along an entire congruence class of the parameter. -/
theorem Frame.hit (g : Frame b d h H K B C D t z)
    (pp : p.Prime) (gt : 2<p) (kp : 0<k) (kd : (p:ℤ)^k∣modulus b d)
    (goal : 4*(h^3-b)*y ≡ h^4+8*b*h+3*v^2 [ZMOD (p:ℤ)^k]) :
    ∃ a : ℤ, ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] → val D t z r ≡ y [ZMOD (p:ℤ)^k] := by
  have cp : IsCoprime ((p:ℤ)^k) D :=
    (g.cp pp gt (dvd_trans (dvd_pow_self _ kp.ne') kd)).pow_left
  obtain ⟨x,w,e⟩ := cp
  refine ⟨w*(H^2*v-t),?_⟩
  intro r hr
  apply (g.move r).recover kd ((g.cp pp gt (dvd_trans (dvd_pow_self _ kp.ne') kd)).pow_left) goal
  apply ((hr.mul_left D).add_left t).trans
  exact Int.modEq_iff_dvd.mpr ⟨x*(H^2*v-t),by linear_combination -(H^2*v-t)*e⟩

#print axioms Frame.hit

end ThreeCubesResearch.CRSplit.Full

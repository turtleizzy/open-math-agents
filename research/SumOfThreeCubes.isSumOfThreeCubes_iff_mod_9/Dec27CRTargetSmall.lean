import Dec27CRTargetHit

/-! Local conditions at 3, 7 and prime divisors of the level, retaining
the arbitrary post-leading digits at divisors d of the residual. -/
namespace ThreeCubesResearch.CRSplit.Full
open Whole

def base7 (b : ZMod 7) : ZMod 7 :=
  if b=3 then 3 else if b=4 ∨ b=0 then 4 else 0

private theorem seven_table : ∀ b : ZMod 7,
    4*((seven b)^3-b)*base7 b=(seven b)^4+8*b*seven b+3*((seven b)^2)^2 ∧
    (base7 b)^3-b≠0 := by decide +kernel

structure BaseMark (b : ℤ) (d p : ℕ) (Y R : ℤ) : Prop where
  nine : p=3 → 9∣b → Y ≡ 4*(1+b/3) [ZMOD 9]
  seven : p=7 → (Y:ZMod 7)=base7 b
  level : 3<p → (p:ℤ)∣b → Y ≡ 4 [ZMOD p]
  power : p∣d → Y^3-b ≡ R [ZMOD (p:ℤ)^(d.factorization p)]

variable {b h H K B C D t z Y R q : ℤ} {d p : ℕ}

private theorem baseline (v : q∣b) (h : ℤ) :
    4*(h^3-b)*h ≡ h^4+8*b*h+3*(h^2)^2 [ZMOD q] := by
  apply Int.modEq_iff_dvd.mpr
  rw [show h^4+8*b*h+3*(h^2)^2-4*(h^3-b)*h=b*(12*h) by ring]
  exact dvd_mul_of_dvd_left v _

theorem Frame.base_seven (g : Frame b d h H K B C D t z) :
    ∃ a : ℤ, ∀ r : ℤ, r ≡ a [ZMOD ((7:ℕ):ℤ)^1] → ((val D t z r:ℤ):ZMod 7)=base7 b := by
  let y : ℤ := (base7 b).val
  have e : 4*(h^3-b)*y ≡ h^4+8*b*h+3*(h^2)^2 [ZMOD ((7:ℕ):ℤ)^1] := by
    rw [pow_one,←ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [g.f.at7,show (y:ZMod 7)=base7 b by simp [y]]
    exact (seven_table b).1
  obtain ⟨a,ha⟩ := g.hit (by decide) (by decide) (by decide)
    (by simpa using mod_seven b d) e
  refine ⟨a,?_⟩
  intro r hr
  have hz := ha r hr
  rw [pow_one,←ZMod.intCast_eq_intCast_iff] at hz
  simpa [y] using hz

theorem Frame.base_choose (g : Frame b d h H K B C D t z)
    (pp : p.Prime) (hm : Mark b d p) (pr : p∣d → (p:ℤ)∣R) :
    ∃ a : ℤ, ∃ k : ℕ, ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] →
      BaseMark b d p (val D t z r) R := by
  by_cases pd : p∣d
  · obtain ⟨gt,p7,pb⟩ := g.f.plan.avoid_small pp pd
    obtain ⟨a,k,ha⟩ := g.sharp_choose pp hm pr
    exact ⟨a,k,fun r hr => ⟨fun _ => by omega,fun h => (p7 h).elim,
      fun _ h => (pb h).elim,(ha r hr).marked⟩⟩
  by_cases p3 : p=3
  · subst p
    by_cases nb : 9∣b
    · have e : ((3:ℕ):ℤ)^2∣b := by simpa using nb
      obtain ⟨a,ha⟩ := g.hit Nat.prime_three (by decide) (by decide : 0<2)
        (dvd_trans e (mod_level b d)) (baseline e h)
      exact ⟨a,2,fun r hr => ⟨fun _ _ => (ha r hr).trans (g.f.nine nb),
        by simp,by simp,fun d => (pd d).elim⟩⟩
    exact ⟨0,0,fun _ _ => ⟨fun _ h => (nb h).elim,by simp,by simp,fun d => (pd d).elim⟩⟩
  have gt : 3<p := by unfold Mark at hm;omega
  by_cases p7 : p=7
  · subst p
    obtain ⟨a,ha⟩ := g.base_seven
    refine ⟨a,1,?_⟩
    intro r hr
    refine ⟨by simp,fun _ => ha r hr,?_,fun w => (pd w).elim⟩
    intro _ pb
    rw [←ZMod.intCast_eq_intCast_iff,ha r hr,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr pb]
    decide
  have pb : (p:ℤ)∣b := by unfold Mark at hm;tauto
  have e : (p:ℤ)^1∣b := by simpa using pb
  obtain ⟨a,ha⟩ := g.hit pp (by omega) (by decide : 0<1)
    (dvd_trans e (mod_level b d)) (baseline e h)
  exact ⟨a,1,fun r hr => ⟨fun h => (p3 h).elim,fun h => (p7 h).elim,
    fun _ _ => (by simpa using ha r hr : val D t z r ≡ h [ZMOD p]).trans (g.f.atB p pp gt pb),
    fun w => (pd w).elim⟩⟩

theorem BaseMark.only (h : BaseMark b d p Y R) (pp : p.Prime) (hm : Mark b d p)
    (h3 : Y^3-b ≡ 1 [ZMOD 3]) (hd : (p:ℤ)∣Y^3-b) : p∣d := by
  rcases hm with rfl|rfl|⟨gt,pb⟩|pd
  · unfold Int.ModEq at h3
    omega
  · apply False.elim
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd
    push_cast at e
    rw [h.seven rfl] at e
    exact (seven_table b).2 e
  · have d1 := ((h.level gt pb).pow 3).dvd_iff.mp (by simpa using dvd_add hd pb)
    have dp : p∣4 := pp.dvd_of_dvd_pow (show p∣4^3 by exact_mod_cast d1)
    have d2 := (pp.dvd_mul.mp (show p∣2*2 from dp)).elim id id
    have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d2
    omega
  · exact pd

#print axioms Frame.base_choose
#print axioms BaseMark.only
end ThreeCubesResearch.CRSplit.Full

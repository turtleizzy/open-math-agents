import Dec28GRSharp

/-!
Two pairs of one triple with integral rational-unit trace
force the level to be a cube or three times a cube.
-/

namespace ThreeCubesResearch.GRGap

variable {n x y z p : ℤ}

def Exceptional (n : ℤ) : Prop := ∃ t : ℤ, n=t^3 ∨ n=3*t^3

private theorem mod_nine (hn : 9∣x^3+y^3+z^3) (hy : 3∣(x+y)*(x-y)^2)
    (hz : 3∣(x+z)*(x-z)^2) : 3∣x ∧ 3∣y ∧ 3∣z := by
  have test : ∀ a b c : ZMod 9, a^3+b^3+c^3=0 → 3*((a+b)*(a-b)^2)=0 →
      3*((a+c)*(a-c)^2)=0 → 3*a=0 ∧ 3*b=0 ∧ 3*c=0 := by decide +kernel
  have n₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr hn
  have y₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr
    (show (9:ℤ)∣3*((x+y)*(x-y)^2) by omega)
  have z₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr
    (show (9:ℤ)∣3*((x+z)*(x-z)^2) by omega)
  push_cast at n₀ y₀ z₀
  obtain ⟨a,b,c⟩ := test x y z n₀ y₀ z₀
  have back (u : ℤ) (e : 3*(u:ZMod 9)=0) : 3∣u := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*u) 9).mp (by push_cast;exact e)
    omega
  exact ⟨back x a,back y b,back z c⟩

private theorem mod_prime (hp : Prime p) (h₃ : ¬p∣3) (hn : p∣x^3+y^3+z^3)
    (hy : p∣(x+y)*(x-y)^2) (hz : p∣(x+z)*(x-z)^2) :
    p∣x ∧ p∣y ∧ p∣z := by
  have split {u : ℤ} (h : p∣(x+u)*(x-u)^2) :
      p∣x^3+u^3 ∨ p∣x^3-u^3 := by
    rcases hp.dvd_mul.mp h with h|h
    · left
      exact h.trans ⟨x^2-x*u+u^2,by ring⟩
    · right
      exact (hp.dvd_of_dvd_pow h).trans ⟨x^2+x*u+u^2,by ring⟩
  have hx : p∣x^3 := by
    rcases split hy with u|u <;> rcases split hz with v|v
    · rw [show x^3=x^3+y^3+(x^3+z^3)-(x^3+y^3+z^3) by ring]
      exact dvd_sub (dvd_add u v) hn
    · rw [show x^3=x^3+y^3+z^3-(x^3+y^3)+(x^3-z^3) by ring]
      exact dvd_add (dvd_sub hn u) v
    · rw [show x^3=x^3+y^3+z^3-(x^3+z^3)+(x^3-y^3) by ring]
      exact dvd_add (dvd_sub hn v) u
    · apply (hp.dvd_mul.mp (show p∣3*x^3 from ?_)).resolve_left h₃
      rw [show 3*x^3=x^3+y^3+z^3+(x^3-y^3)+(x^3-z^3) by ring]
      exact dvd_add (dvd_add hn u) v
  have other {u : ℤ} (h : p∣(x+u)*(x-u)^2) : p∣u := by
    apply hp.dvd_of_dvd_pow (n:=3)
    rcases split h with e|e
    · simpa using dvd_sub e hx
    · simpa using dvd_sub hx e
  exact ⟨hp.dvd_of_dvd_pow hx,other hy,other hz⟩

private theorem common_prime (h : ¬Exceptional n) (hn : n=x^3+y^3+z^3)
    (hy : n∣3*((x+y)*(x-y)^2)) (hz : n∣3*((x+z)*(x-z)^2)) :
    ∃ p : ℕ, p.Prime ∧ (p:ℤ)∣x ∧ (p:ℤ)∣y ∧ (p:ℤ)∣z := by
  have cut {m : ℤ} (e : n=m ∨ n=3*m) : m.natAbs≠1 := by
    intro eq
    apply h
    rcases (show m=1 ∨ m= -1 by omega) with t|t <;>
      exact ⟨m,by rw [show m^3=m by rw [t];norm_num];exact e⟩
  by_cases ht : 3∣n
  · obtain ⟨m,hm⟩ := ht
    obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd (cut (Or.inr hm))
    have hq₀ : (q:ℤ)∣m := Int.natCast_dvd.mpr hqm
    rw [hm] at hy hz
    have h₁ := hq₀.trans ((mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)).mp hy)
    have h₂ := hq₀.trans ((mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)).mp hz)
    refine ⟨q,hq,?_⟩
    by_cases ht : (q:ℤ)∣3
    · have h₃ : (q:ℤ)=3 := by
        have h₄ : q∣3 := by exact_mod_cast ht
        exact_mod_cast (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h₄
      rw [h₃] at h₁ h₂ hq₀ ⊢
      exact mod_nine (by rw [←hn,hm];omega) h₁ h₂
    · exact mod_prime (Nat.prime_iff_prime_int.mp hq) ht
        (by rw [←hn,hm];exact dvd_mul_of_dvd_right hq₀ _) h₁ h₂
  · obtain ⟨q,hq,hqn⟩ := Nat.exists_prime_and_dvd (cut (Or.inl rfl))
    have hq₀ : (q:ℤ)∣n := Int.natCast_dvd.mpr hqn
    have h₁ : ¬(q:ℤ)∣3 := by
      intro t
      have h₂ : q∣3 := by exact_mod_cast t
      have h₃ : (q:ℤ)=3 := by
        exact_mod_cast (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h₂
      exact ht (h₃ ▸ hq₀)
    have hp := Nat.prime_iff_prime_int.mp hq
    exact ⟨q,hq,mod_prime hp h₁ (by rw [←hn];exact hq₀)
      (hp.dvd_or_dvd (hq₀.trans hy) |>.resolve_left h₁)
      (hp.dvd_or_dvd (hq₀.trans hz) |>.resolve_left h₁)⟩

theorem two_pairs (hn : n=x^3+y^3+z^3)
    (hy : n∣3*((x+y)*(x-y)^2)) (hz : n∣3*((x+z)*(x-z)^2)) :
    Exceptional n := by
  induction n using WellFounded.induction (measure (fun n : ℤ => n.natAbs)).wf
      generalizing x y z with
  | h n ih =>
    by_contra bad
    obtain ⟨p,hp,⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := common_prime bad hn hy hz
    let m := a^3+b^3+c^3
    have f : n=(p:ℤ)^3*m := by rw [hn,ha,hb,hc];unfold m;ring
    have hm : m≠0 := by
      intro e
      exact bad ⟨0,Or.inl (by rw [f,e];ring)⟩
    have lt : m.natAbs<n.natAbs := by
      rw [f,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hm)
        (one_lt_pow₀ hp.one_lt (by decide))
    have pp : (p:ℤ)^3≠0 := pow_ne_zero 3 (Nat.prime_iff_prime_int.mp hp).ne_zero
    have h₁ : m∣3*((a+b)*(a-b)^2) := by
      apply (mul_dvd_mul_iff_left pp).mp
      rw [←f,show (p:ℤ)^3*(3*((a+b)*(a-b)^2))=3*((x+y)*(x-y)^2) by rw [ha,hb];ring]
      exact hy
    have h₂ : m∣3*((a+c)*(a-c)^2) := by
      apply (mul_dvd_mul_iff_left pp).mp
      rw [←f,show (p:ℤ)^3*(3*((a+c)*(a-c)^2))=3*((x+z)*(x-z)^2) by rw [ha,hc];ring]
      exact hz
    obtain ⟨t,e|e⟩ := ih m lt rfl h₁ h₂
    · exact bad ⟨p*t,Or.inl (by rw [f,e];ring)⟩
    · exact bad ⟨p*t,Or.inr (by rw [f,e];ring)⟩

#print axioms two_pairs

end ThreeCubesResearch.GRGap

import Dec30NXTBoundOrbit

/-! A sequence with bounded growth avoids every finite list of classes whose recurrences are separated by fifth powers. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {B K H : ℤ}

theorem escape (hb : 0<B) (hk : 0<K) (S : ℤ → Prop) (L : ℤ → ℚ → Prop)
    (jump : ∀ h, S h → ∃ g, S g ∧ h<g ∧ g≤K*h)
    (sep : ∀ h g z, S h → S g → h<g → L h z → L g z → h^5≤B*g)
    (bad : Finset ℚ) (h : S H) (high : B*K^bad.card<H) :
    ∃ G, S G ∧ H≤G ∧ G≤K^bad.card*H ∧ ∀ z ∈ bad, ¬L G z := by
  have k1 : 1≤K := by omega
  induction bad using Finset.strongInductionOn generalizing H with
  | _ bad ih =>
    have hp : 0<H := (show 0<B*K^bad.card by positivity).trans high
    by_cases ok : ∀ z ∈ bad, ¬L H z
    · exact ⟨H,h,le_rfl,le_mul_of_one_le_left hp.le (one_le_pow₀ k1),ok⟩
    push Not at ok
    obtain ⟨z,hz,w⟩ := ok
    obtain ⟨j,sj,i,jk⟩ := jump _ h
    have e := Finset.card_erase_add_one hz
    have v : B*K^(bad.erase z).card < j := by
      apply lt_of_le_of_lt _ (high.trans i)
      rw [←e,pow_succ]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) k1) hb.le
    obtain ⟨G,y,s,t,q⟩ := ih _ (Finset.erase_ssubset hz) sj v
    have lim : G≤K^bad.card*H := by
      rw [←e,pow_succ,mul_assoc]
      exact t.trans (mul_le_mul_of_nonneg_left jk (by positivity))
    refine ⟨G,y,i.le.trans s,lim,?_⟩
    intro x hx f
    by_cases xe : x=z
    · subst x
      have r := sep _ _ _ h y (i.trans_le s) w f
      have k : B*G < H^2 := by
        calc
          _ ≤ B*(K^bad.card*H) := mul_le_mul_of_nonneg_left lim hb.le
          _ = B*K^bad.card*H := by ring
          _ < H*H := mul_lt_mul_of_pos_right high hp
          _ = _ := by ring
      exact not_lt_of_ge (pow_le_pow_right₀ (show 1≤H by omega) (show 2≤5 by decide))
        (r.trans_lt k)
    exact q x (Finset.mem_erase.mpr ⟨xe,hx⟩) f

#print axioms escape
end Toric

end ThreeCubesResearch.NX

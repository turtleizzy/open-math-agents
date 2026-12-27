import Dec27MxDenom

/-! Only split primes can stand in the way of integral recovery. -/
namespace ThreeCubesResearch.GUCone.Approx

variable {n k w y g e u v : ℤ} {p : ℕ}

theorem Denom.split (h : Denom n k w y g e u v) (hp : p.Prime)
    (hd : (p:ℤ)∣e) : p%3=1 := by
  have hm : p%3≠0 := by
    intro hm
    have ep : p=3 := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm)).resolve_left (by decide)
      |>.symm
    subst p
    exact Int.prime_three.not_isUnit (h.no_three.symm.isUnit_of_dvd hd)
  by_contra h1
  have hi : p%3=2 := by omega
  let : Fact p.Prime := ⟨hp⟩
  have hx : (u:ZMod p)^2+u*v+v^2=0 := by
    have hn : (p:ℤ)∣u^2+u*v+v^2 := by
      rw [h.norm]
      exact dvd_mul_of_dvd_right (dvd_pow hd (by decide : 3≠0)) _
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hn
  have he : (u:ZMod p)=v := (InertPrimeCancellation.cube_bijective hi).injective
    (by linear_combination ((u:ZMod p)-v)*hx)
  have hv : (p:ℤ)∣v-u := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simp [he])
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
    ((coprime_factor h.unit_gap hd).isUnit_of_dvd hv)

theorem Denom.dvd_iff (h : Denom n k w y g e u v) (c : ℤ) :
    (w+y^2 ∣ c*k ↔ e∣c) ∧ (w+y^2 ∣ c*(n-y^3) ↔ e∣c) := by
  have hh {a : ℤ} (ha : IsCoprime e a) : g*e∣c*(g*a) ↔ e∣c := by
    rw [mul_left_comm c,mul_dvd_mul_iff_left h.pos.ne']
    exact ⟨ha.dvd_of_dvd_mul_right,fun hc => dvd_mul_of_dvd_left hc _⟩
  rw [h.scale,h.frame,h.gap]
  exact ⟨hh (by simpa [sub_eq_add_neg,mul_comm] using h.unit.add_mul_right_right (-y)),
    hh h.unit_gap⟩

theorem Denom.remove (h : Denom n k w y g e u v)
    (hc : ∀ p : ℕ, p.Prime → p%3=1 → ∀ i : ℕ, (p:ℤ)^i∣w+y^2 → (p:ℤ)^i∣k) :
    e=1 := by
  by_contra hne
  have he := h.posE
  obtain ⟨q,hq,hqe⟩ := Int.exists_prime_and_dvd (show e.natAbs≠1 by omega)
  have hp := Int.prime_iff_natAbs_prime.mp hq
  have hpe : (q.natAbs:ℤ)∣e := by simpa using hqe
  let p := q.natAbs
  have hs : p%3=1 := h.split hp hpe
  have hd : ∀ i : ℕ, (p:ℤ)^i∣g := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 : (p:ℤ)^(i+1)∣k :=
        hc p hp hs (i+1) (by rw [h.scale,pow_succ];exact mul_dvd_mul ih hpe)
      rw [h.frame] at h1
      have ht : IsCoprime e (u-e*y) := by
        simpa [sub_eq_add_neg,mul_comm] using h.unit.add_mul_right_right (-y)
      exact (coprime_factor ht hpe).pow_left.dvd_of_dvd_mul_right h1
  have hbound := Int.le_of_dvd h.pos (hd g.natAbs)
  have hm : (g.natAbs:ℤ) < (p:ℤ)^g.natAbs := by
    exact_mod_cast Nat.lt_pow_self hp.one_lt (n:=g.natAbs)
  omega

#print axioms Denom.split
#print axioms Denom.remove
end ThreeCubesResearch.GUCone.Approx

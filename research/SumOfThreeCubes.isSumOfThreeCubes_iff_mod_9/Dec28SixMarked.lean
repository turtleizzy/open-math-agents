import Dec28SixAxis

/-! The moving primes on the plane, including those that divide the denominator. -/
namespace ThreeCubesResearch.Sixth

open CubicReturn.Line

variable {p : ℕ} {a b n j : ℤ}

theorem simple_cube (hp : p.Prime) (h3 : ¬(p:ℤ)∣3) (hu : ¬(p:ℤ)∣b)
    {x : ZMod p} (e : (a:ZMod p)*x^3=b) (k : ℕ) :
    ∃ c : ℤ, a*c^3 ≡ b [ZMOD (p:ℤ)^k] ∧ ¬(p:ℤ)∣c := by
  let _ : Fact p.Prime := ⟨hp⟩
  have na := left_ne_zero_of_mul (e.symm ▸ CRSplit.cast_ne hu : (a:ZMod p)*x^3≠0)
  have nx : x≠0 := fun ex => CRSplit.cast_ne hu (by rw [←e,ex];simp)
  obtain ⟨c,hc⟩ := cube_regular p a b x.val (by
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast CRSplit.cast_ne h3) na)
      (pow_ne_zero 2 nx)) (by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [ZMod.natCast_zmod_val,e]
      ring) (k+1)
  refine ⟨c,Int.ModEq.symm (Int.modEq_iff_dvd.mpr (dvd_trans
    (pow_dvd_pow _ (by omega)) hc)),?_⟩
  intro d
  have v := dvd_sub (dvd_mul_of_dvd_right (dvd_pow d (by decide : 3≠0)) a)
    (dvd_trans (dvd_pow_self _ (by omega)) hc)
  exact hu (by simpa using v)

theorem at_moving (hp : p.Prime) (hw : (p:ℤ)∣W n j) (k : ℕ) : At n j p k := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨h3,hn⟩ := prime_unit hp hw
  by_cases hb : (p:ℤ)∣B n j
  · obtain ⟨x,hx⟩ := prime_cube hp hw
    have u := CRSplit.cast_ne (no_common hp hw)
    let l := A n j^6-2*B n j^6
    have e : (l:ZMod p)*(x/(A n j:ZMod p)^2)^3=n := by
      unfold l
      push_cast
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hb,div_pow,← pow_mul]
      norm_num
      rw [mul_div_cancel₀ _ (pow_ne_zero 6 u),hx]
    obtain ⟨c,hc,_⟩ := simple_cube hp h3 hn e k
    refine ⟨c,0,?_,fun d => (hn d).elim⟩
    convert hc using 1
    unfold l bin form K coeff
    ring
  obtain ⟨m,hm⟩ := lift hp hw k
  exact use_form (m:=m) (c:=0) hp hb k (by simpa [form] using hm) (fun d => (hn d).elim)

#print axioms at_moving

end ThreeCubesResearch.Sixth

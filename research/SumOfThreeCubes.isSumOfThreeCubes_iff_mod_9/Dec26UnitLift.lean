import Dec26Exclusion

/-! Elementary lifting of a unit cube, controlling the residue at 3
to one extra digit. The starting precision is one at a prime other
than 3 and three at 3. -/
namespace ThreeCubesResearch.CubicPatch

variable {q d : ℕ} {s a n : ℤ}

lemma cube_step (hq : q.Prime) (scale : (3:ℤ)=(q:ℤ)^d*s)
    (ns : ¬(q:ℤ)∣s) (ha : ¬(q:ℤ)∣a) (j : ℕ)
    (he : (q:ℤ)^(2*d+1+j)∣a^3-n) :
    ∃ b : ℤ, b ≡ a [ZMOD (q:ℤ)^(d+1)] ∧ (q:ℤ)^(2*d+1+(j+1))∣b^3-n := by
  obtain ⟨w,hw⟩ := he
  have pr := Nat.prime_iff_prime_int.mp hq
  have co := (pr.coprime_iff_not_dvd.mpr ns).mul_right
    ((pr.coprime_iff_not_dvd.mpr ha).pow_right (n:=2))
  obtain ⟨r,t,rt⟩ := co
  let y := -w*t
  have hl : w+s*a^2*y=(q:ℤ)*(r*w) := by unfold y;linear_combination -w*rt
  let u := (q:ℤ)^(d+1+j)*y
  have hu : (q:ℤ)^(d+1)∣u := dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) y
  refine ⟨a+u,Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr hu),?_⟩
  have hd : (q:ℤ)^(2*d+1+(j+1))∣u^2 := by
    unfold u
    rw [mul_pow,←pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have first : a^3-n+3*a^2*u=(q:ℤ)^(2*d+1+(j+1))*(r*w) := by
    rw [hw,show (q:ℤ)^(2*d+1+(j+1))=(q:ℤ)^(2*d+1+j)*q by
      rw [←pow_succ];congr 1]
    have e : 3*a^2*u=(q:ℤ)^(2*d+1+j)*(s*a^2*y) := by
      unfold u
      rw [scale,show 2*d+1+j=d+(d+1+j) by omega,pow_add]
      ring
    rw [e,←mul_add,hl,mul_assoc]
  rw [show (a+u)^3-n=(a^3-n+3*a^2*u)+u^2*(3*a+u) by ring,first]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hd _)

theorem cube_precision (hq : q.Prime) (scale : (3:ℤ)=(q:ℤ)^d*s)
    (ns : ¬(q:ℤ)∣s) (ha : ¬(q:ℤ)∣a) (he : (q:ℤ)^(2*d+1)∣a^3-n) (j : ℕ) :
    ∃ b : ℤ, b ≡ a [ZMOD (q:ℤ)^(d+1)] ∧ (q:ℤ)^(2*d+1+j)∣b^3-n := by
  induction j with
  | zero => exact ⟨a,Int.ModEq.refl _,he⟩
  | succ j ih =>
    obtain ⟨b,hb,hd⟩ := ih
    have nb : ¬(q:ℤ)∣b := mt (hb.of_dvd (dvd_pow (dvd_refl _) (by omega))).dvd_iff.mp ha
    obtain ⟨c,hc,he⟩ := cube_step hq scale ns nb j hd
    exact ⟨c,hc.trans hb,he⟩

theorem cube_smooth (hq : q.Prime) (ne : q≠3)
    {x : ZMod q} (nx : x≠0) (eq : x^3=(n:ZMod q)) (j : ℕ) :
    ∃ b : ℤ, (b:ZMod q)=x ∧ (q:ℤ)^j∣b^3-n := by
  let : Fact q.Prime := ⟨hq⟩
  let a := (x.val:ℤ)
  have ax : (a:ZMod q)=x := by simp [a]
  have na : ¬(q:ℤ)∣a := fun ha => nx (ax.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha))
  have ns : ¬(q:ℤ)∣3 := by
    exact_mod_cast (mt (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp ne)
  have he : (q:ℤ)∣a^3-n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (by rw [Int.cast_sub,Int.cast_pow,ax,eq,sub_self])
  obtain ⟨b,hb,hd⟩ := cube_precision (d:=0) (n:=n) hq (by simp) ns na (by simpa) j
  refine ⟨b,((ZMod.intCast_eq_intCast_iff _ _ q).mpr (by simpa using hb)).trans ax,
    dvd_trans (pow_dvd_pow _ (by omega)) hd⟩

#print axioms cube_smooth
end ThreeCubesResearch.CubicPatch

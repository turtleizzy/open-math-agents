import Dec26AdjustedLaw

/-! A finite-field consequence of the Steinberg relation, proved by
dividing a cube by a prime power. Zero is allowed for the added cube. -/
namespace ThreeCubesResearch.AdjustedCubic

variable {q d e : ℕ} {x y z : ℤ}

theorem divide_cube {d : ℕ} {z : ℤ} (hp : q.Prime) (h : (q:ℤ)^d ∣ z^3) :
    ∃ c : ℤ, z^3=(q:ℤ)^d*c ∧ ((q:ℤ)∣c ∨ (3∣d ∧ ∃ k : ℤ, c=k^3)) := by
  by_cases hd : d=0
  · subst d
    exact ⟨z^3,by simp,Or.inr ⟨dvd_zero _,z,rfl⟩⟩
  have pr := Nat.prime_iff_prime_int.mp hp
  obtain ⟨u,hu⟩ := pr.dvd_of_dvd_pow (dvd_trans (dvd_pow (dvd_refl (q:ℤ)) hd) h)
  rw [hu,mul_pow] at h ⊢
  by_cases one : d=1
  · subst d
    exact ⟨q^2*u^3,by ring, Or.inl (dvd_mul_of_dvd_left
      (dvd_pow (dvd_refl _) (by decide)) _)⟩
  by_cases two : d=2
  · subst d
    exact ⟨q*u^3,by ring,Or.inl (dvd_mul_right _ _)⟩
  have hl : d=d-3+3 := by omega
  have hd' : (q:ℤ)^(d-3)∣u^3 := by
    obtain ⟨k,hk⟩ := h
    refine ⟨k,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 3 pr.ne_zero)
    rw [show (q:ℤ)^d=(q:ℤ)^(d-3)*(q:ℤ)^3 by rw [←pow_add,←hl]] at hk
    linear_combination hk
  obtain ⟨c,hc,hc'⟩ := divide_cube hp hd'
  refine ⟨c,?_,?_⟩
  · rw [hc,←mul_assoc,←pow_add,show 3+(d-3)=d by omega]
  rcases hc' with a|⟨a,b⟩
  · exact Or.inl a
  · exact Or.inr ⟨by omega,b⟩
termination_by d
decreasing_by omega

lemma power_decompose (hp : q.Prime) (hx : x ≠ 0) :
    ∃ i : ℕ, ∃ u : ℤ, ¬(q:ℤ)∣u ∧ x=(q:ℤ)^i*u := by
  obtain ⟨i,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hx) q hp.ne_one
  have hc : (x.natAbs:ℤ)=(q:ℤ)^i*(u:ℤ) := by exact_mod_cast he
  rcases Int.natAbs_eq x with e|e
  · exact ⟨i,u,mt Int.ofNat_dvd.mp hu,e.trans hc⟩
  · exact ⟨i,-(u:ℤ),mt (fun hd => Int.ofNat_dvd.mp (dvd_neg.mp hd)) hu,
      e.trans (by rw [hc,mul_neg])⟩

variable [hp : Fact q.Prime]

lemma unit_cube_power (sq : q%3=1) {v : ZMod q} (hv : v≠0) :
    (v^3)^((q-1)/3)=1 := by
  rw [←pow_mul,show 3*((q-1)/3)=q-1 by omega,ZMod.pow_card_sub_one_eq_one hv]

lemma kill_exponent (sq : q%3=1) {v : ZMod q} (hv : v≠0) (hd : 3∣d) :
    v^(((q-1)/3)*d)=1 := by
  obtain ⟨i,hi⟩ := hd
  rw [hi,←mul_assoc,mul_comm _ 3,pow_mul,pow_mul,unit_cube_power sq hv,one_pow]

lemma tame_ordered (sq : q%3=1) (hx : (x:ZMod q)≠0) (hy : (y:ZMod q)≠0)
    (hle : d≤e) (eq : (q:ℤ)^d*x+z^3=(q:ℤ)^e*y) :
    (x:ZMod q)^(((q-1)/3)*e)=(y:ZMod q)^(((q-1)/3)*d) := by
  have dv : (q:ℤ)^d∣z^3 := by
    rw [show z^3=(q:ℤ)^e*y-(q:ℤ)^d*x by linear_combination eq]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ hle) _) (dvd_mul_right _ _)
  obtain ⟨c,hc,hc'⟩ := divide_cube hp.out dv
  have he : x+c=(q:ℤ)^(e-d)*y := by
    apply mul_left_cancel₀ (pow_ne_zero d (Nat.prime_iff_prime_int.mp hp.out).ne_zero)
    rw [mul_add, ←mul_assoc,←pow_add,Nat.add_sub_of_le hle,←hc,eq]
  have hv := congrArg (fun b : ℤ => (b:ZMod q)) he
  push_cast at hv
  rw [ZMod.natCast_self] at hv
  rcases hc' with h|⟨h,k,hk⟩
  · rw [(ZMod.intCast_zmod_eq_zero_iff_dvd c q).mpr h,add_zero] at hv
    by_cases ht : e=d
    · rw [ht,Nat.sub_self,pow_zero,one_mul] at hv
      rw [hv,ht]
    rw [zero_pow (by omega : e-d≠0),zero_mul] at hv
    exact (hx hv).elim
  rw [kill_exponent sq hy h]
  by_cases ht : e=d
  · rw [ht,kill_exponent sq hx h]
  rw [zero_pow (by omega : e-d≠0),zero_mul,hk,Int.cast_pow] at hv
  have hr : (x:ZMod q)=(-(k:ZMod q))^3 := by linear_combination hv
  have nk : -(k:ZMod q)≠0 := by
    intro h0
    rw [hr,h0,zero_pow (by decide : (3:ℕ)≠0)] at hx
    exact hx rfl
  rw [hr,pow_mul,unit_cube_power sq nk,one_pow]

theorem tame (sq : q%3=1) (hx : (x:ZMod q)≠0) (hy : (y:ZMod q)≠0)
    (eq : (q:ℤ)^d*x+z^3=(q:ℤ)^e*y) :
    (x:ZMod q)^(((q-1)/3)*e)=(y:ZMod q)^(((q-1)/3)*d) := by
  rcases le_total d e with h|h
  · exact tame_ordered sq hx hy h eq
  · exact (tame_ordered (z:=-z) sq hy hx h (by linear_combination -eq)).symm

#print axioms tame
end ThreeCubesResearch.AdjustedCubic

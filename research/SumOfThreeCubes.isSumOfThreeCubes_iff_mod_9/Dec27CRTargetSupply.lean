import Dec27CRTargetPower

/-! Elementary supply for simultaneous sextic and cubic prescriptions.
The same positive integer has a pure cubic norm, a sum of two squares,
and an Eisenstein norm. -/

namespace ThreeCubesResearch.CRSplit.Full
open Whole

def joint {R : Type*} [CommRing R] (w : R) : R := (1+w^2)^6-3*w^2

theorem joint_gt {w : ℤ} (hw : w≠0) : 1 < joint w := by
  rw [show joint w=1+w^2*(3+15*w^2+20*w^4+15*w^6+6*w^8+w^10) by unfold joint;ring]
  exact lt_add_of_pos_right _ (by positivity)

theorem joint_factor {F : Type*} [Field F] (h17 : (17:F)≠0)
    {w : F} (h : joint w=0) : w≠0 ∧ 3+2*w^2≠0 := by
  refine ⟨fun z => by simp [z,joint] at h,?_⟩
  intro e
  have he : 2*(1+w^2)=-1 := by linear_combination e
  have hh := congrArg (fun a : F => a^6) he
  unfold joint at h
  apply pow_ne_zero 2 h17
  linear_combination 64*h+96*e-hh

variable {p : ℕ}

theorem joint_split (pp : p.Prime) (gt : 17<p) {w : ZMod p} (h : joint w=0) :
    p%3=1 ∧ p%4=1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  have h17 : (17:ZMod p)≠0 := by
    intro e
    have he : ((17:ℕ):ZMod p)=0 := by exact_mod_cast e
    have := Nat.le_of_dvd (by decide : 0<17) ((ZMod.natCast_eq_zero_iff _ p).mp he)
    omega
  obtain ⟨hw,ha⟩ := joint_factor h17 h
  let x := (1+w^2)^3
  have h1 : (x-2)^2+(w*(3+2*w^2))^2=0 := by
    unfold x
    unfold joint at h
    linear_combination h
  have h3 : (2*x-3*w^2)^2+3*(w^2*(3+2*w^2))^2=0 := by
    unfold x
    unfold joint at h
    linear_combination 4*h
  constructor
  · by_contra bad
    have hi : p%3=2 := by
      have h : ¬3 ∣ p := by
        intro hd
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp hd
        omega
      omega
    exact mul_ne_zero (pow_ne_zero 2 hw) ha (inert_norm pp (by omega) hi h3).2
  have nh : p%4≠3 := by
    apply (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mp
    refine ⟨(x-2)/(w*(3+2*w^2)),?_⟩
    rw [← pow_two,div_pow]
    apply (eq_div_iff (pow_ne_zero 2 (mul_ne_zero hw ha))).mpr
    linear_combination -h1
  obtain ⟨m,hm⟩ := pp.odd_of_ne_two (by omega)
  omega

theorem joint_root (pp : p.Prime) {b t : ℤ}
    (hd : (p:ℤ)∣joint (3*b^2*t^3)) :
    ¬(p:ℤ)∣b ∧ ¬(p:ℤ)∣t ∧ ∃ a : ℤ, (p:ℤ)∣a^3-b := by
  let _ : Fact p.Prime := ⟨pp⟩
  let w : ZMod p := 3*(b:ZMod p)^2*(t:ZMod p)^3
  have eq : joint w=0 := by
    simpa [joint,w] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  have hw : w≠0 := fun z => by simp [z,joint] at eq
  have hb : ¬(p:ℤ)∣b := by
    intro e
    exact hw (by simp [w,(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr e])
  have ht : ¬(p:ℤ)∣t := by
    intro e
    exact hw (by simp [w,(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr e])
  let r := 3*(b:ZMod p)*t^2
  have hr : r≠0 := fun z => hw (by rw [show w=r*b*t by unfold w r;ring,z];ring)
  let a := (1+w^2)^2/r
  refine ⟨hb,ht,a.val,?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [ZMod.natCast_zmod_val,sub_eq_zero]
  unfold a
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero _ hr)).mpr
  unfold w r
  unfold joint w at eq
  linear_combination eq

variable {b : ℤ} {d : ℕ}

/-- A direct positive value whose every prime factor is eligible at
the cubic and congruent to one modulo twelve. -/
theorem joint_supply (hb : b≠0) (dp : 0<d) (P : ℕ) :
    ∃ e : ℕ, 1<e ∧ SexticPlan b d e ∧ ∀ p, p.Prime → p∣e → P<p := by
  let T := max 17 (max P (42*b.natAbs*d))
  let t : ℤ := T.factorial
  have ht : t≠0 := by unfold t;exact_mod_cast Nat.factorial_ne_zero T
  let e := (joint (3*b^2*t^3)).natAbs
  have he : 1<e := by
    have := joint_gt (show 3*b^2*t^3≠0 by positivity)
    unfold e
    omega
  have prop (p : ℕ) (pp : p.Prime) (pe : p∣e) :
      T<p ∧ p%3=1 ∧ p%4=1 ∧ ¬(p:ℤ)∣b ∧ ∃ a : ℤ, (p:ℤ)∣a^3-b := by
    have hd : (p:ℤ)∣joint (3*b^2*t^3) := Int.natCast_dvd.mpr pe
    obtain ⟨hn,nt,hr⟩ := joint_root pp hd
    have gt : T<p := by
      by_contra! h
      apply nt
      unfold t
      exact_mod_cast Nat.dvd_factorial pp.pos h
    have hj : joint (3*(b:ZMod p)^2*(t:ZMod p)^3)=0 := by
      simpa [joint] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    obtain ⟨h3,h4⟩ := joint_split pp (by unfold T at gt;omega) hj
    exact ⟨gt,h3,h4,hn,hr⟩
  refine ⟨e,he,⟨by omega,?_,?_,?_⟩,?_⟩
  · intro p pp pe
    obtain ⟨_,h,_,hn,hr⟩ := prop p pp pe
    exact ⟨h,hn,hr⟩
  · by_contra bad
    obtain ⟨p,pp,pe,pd⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have h := (prop p pp pe).1
    have := Nat.le_of_dvd (show 0<42*b.natAbs*d by positivity) pd
    unfold T at h
    omega
  · exact fun p pp pe => (prop p pp pe).2.2.1
  intro p pp pe
  have h := (prop p pp pe).1
  unfold T at h
  omega

theorem prime_supply (hb : b≠0) (dp : 0<d) (P : ℕ) :
    ∃ p : ℕ, P<p ∧ p.Prime ∧ SexticPlan b d p := by
  obtain ⟨e,he,g,h⟩ := joint_supply hb dp P
  obtain ⟨p,pp,pe⟩ := Nat.exists_prime_and_dvd (show e≠1 by omega)
  exact ⟨p,h p pp pe,pp,pp.pos,fun q pq qp => g.good q pq (dvd_trans qp pe),
    g.avoid.coprime_dvd_left pe,fun q pq qp => g.four q pq (dvd_trans qp pe)⟩

#print axioms joint_supply
#print axioms prime_supply
end ThreeCubesResearch.CRSplit.Full

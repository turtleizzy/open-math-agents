import Dec27IDSameConstruct

/-! Control of additional cancellation in the two marks. -/
namespace ThreeCubesResearch.ID.Same
open MixedResolventChord (A B d D r)

variable {a b c u l e n g j x y z m : ℤ}

theorem content (hd : 4*l=u^2*b^6+3*a^2*c^2) (hn : 4*n=u^3*b^6-9*u*a^2*c^2+4*c^3)
    (he : e=u*l-c^3) (hc : IsCoprime c u) (hl : IsCoprime c l)
    (h : g∣e) (k : g∣u*l+n) :
    g∣3*(c-u*a^2) ∧ g∣3*(b^6-a^6) := by
  have hgc : IsCoprime g c := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ h
    rw [he,show u*l-c^3=u*l+c*(-c^2) by ring]
    exact (hc.symm.mul_left hl.symm).add_mul_left_left _
  have hgu : IsCoprime g u := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ h
    rw [he,show u*l-c^3= -(c^3)+u*l by ring]
    exact hc.pow_left.neg_left.add_mul_left_left _
  have hi : u*l+n=2*e+3*c^2*(c-u*a^2) := by
    apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    linear_combination hn-u*hd-8*he
  have hj : g∣3*(c-u*a^2) := by
    apply (show IsCoprime g (c^2) from hgc.pow_right).dvd_of_dvd_mul_left
    rw [show c^2*(3*(c-u*a^2))=u*l+n-2*e by linear_combination -hi]
    exact dvd_sub k (dvd_mul_of_dvd_right h _)
  refine ⟨hj,?_⟩
  apply (show IsCoprime g (u^3) from hgu.pow_right).dvd_of_dvd_mul_left
  have hh : u^3*(3*(b^6-a^6))=12*e+3*(c-u*a^2)*(4*c^2+c*u*a^2+u^2*a^4) := by
    linear_combination -3*u*hd-12*he
  rw [hh]
  exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hj _)

theorem Primitive.content (h : Primitive a u b c j n x y z)
    (hg : g∣u*d j (a*c)-c^3) (hk : g∣u*d j (a*c)+n) :
    g∣3*(c-u*a^2) ∧ g∣3*(b^6-a^6) := by
  have hc : IsCoprime c (d j (a*c)) := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ (dvd_pow_self _ (by decide : (3:ℕ)≠0))
    have hd := h.de.symm.add_mul_right_left (-u)
    rw [show u*d j (a*c)-c^3+ -u*d j (a*c)= -(c^3) by ring] at hd
    simpa using hd.neg_left
  exact Same.content h.d_eq h.level_eq rfl h.uc.symm hc hg hk

private theorem no_factor (h : Primitive a u b c j n x y z)
    (h3 : ¬(3:ℤ)∣u*b^3) (ha : IsCoprime u a) (hl : d j (a*c)≠0) :
    IsCoprime (d j (a*c)) (A j (a*c)+B j (a*c)) := by
  rw [(MixedResolventChord.intrinsic j (a*c)).1,
    show D j (a*c)=r j (a*c)*(d j (a*c)-3*(a*c)^2) by unfold D r d;ring,h.r_eq]
  apply isCoprime_of_prime_dvd (fun e => hl e.1)
  intro p hp hd hm
  have hi : p∣(u*b^3)^2+3*(a*c)^2 := by
    rw [show (u*b^3)^2+3*(a*c)^2=4*d j (a*c) by linear_combination -h.d_eq]
    exact dvd_mul_of_dvd_right hd _
  have hk : p∣u*b^3 ∧ p∣3*(a*c)^2 := by
    rcases hp.dvd_mul.mp hm with hr|hr
    · exact ⟨hr,(dvd_add_right (hr.trans (dvd_pow_self _ (by decide : (2:ℕ)≠0)))).mp hi⟩
    have hv := (dvd_sub_right hd).mp hr
    exact ⟨hp.dvd_of_dvd_pow ((dvd_add_left hv).mp hi),hv⟩
  have hpn : ¬p∣b := by
    intro hb
    obtain ⟨i,k,he⟩ := h.db
    apply hp.not_dvd_one
    rw [←he]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hb _)
  have hpu := (hp.dvd_mul.mp hk.1).resolve_right (fun hg => hpn (hp.dvd_of_dvd_pow hg))
  have hpt : ¬p∣3 := fun hg => h3 ((hp.irreducible.dvd_symm Int.prime_three.irreducible hg).trans hk.1)
  have hpa := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hk.2).resolve_left hpt)
  obtain ⟨i,k,he⟩ := ha.mul_right h.uc
  apply hp.not_dvd_one
  rw [←he]
  exact dvd_add (dvd_mul_of_dvd_right hpu _) (dvd_mul_of_dvd_right hpa _)

theorem Primitive.first_minimal (h : Primitive a u b c j n x y z)
    (h3 : ¬(3:ℤ)∣u*b^3) (ha : IsCoprime u a) (hl : d j (a*c)≠0)
    (hm : clears (first a b c j) m) : b*d j (a*c)∣m := by
  have hb : b∣m := ((h.common b).mpr (dvd_refl b)).1 m hm
  have hd : d j (a*c)∣m := by
    apply (no_factor h h3 ha hl).dvd_of_dvd_mul_right
    rw [mul_add]
    exact dvd_trans (dvd_mul_left _ b) (dvd_add hm.1 hm.2.1)
  exact h.db.symm.mul_dvd hb hd

#print axioms content
#print axioms Primitive.content
#print axioms Primitive.first_minimal

end ThreeCubesResearch.ID.Same

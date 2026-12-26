import Dec26PrimitiveMove

/-! One progression of shears avoids every odd inert prime
simultaneously. No squarefreeness hypotheses are used. -/
namespace ThreeCubesResearch.PrimitiveLift
open NormLift

variable {n L z x y a b c d m M t E P : ℤ} {p : ℕ}

def Away (R P : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p%3=2 → p≠2 → (p:ℤ) ∣ R → ¬(p:ℤ) ∣ P

private theorem first_bad (he : E≠0) (hp : p.Prime) (hd : (p:ℤ) ∣ E)
    (hs : ¬(p:ℤ) ∣ M*(sw E P+t*E)) : (p:ℤ) ∣ P := by
  by_contra h
  apply hs
  apply dvd_mul_of_dvd_right
  refine dvd_add ?_ (dvd_mul_of_dvd_right hd _)
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  rw [sw_value he hp hd,if_neg h]

private theorem unit_step (hp : p.Prime)
    (hs : ¬(p:ℤ) ∣ (6*n*(a*d-b*c)*L*m)*M) :
    ¬(p:ℤ) ∣ 6*n*(a*d-b*c)*(3*((6*n*(a*d-b*c)*L*m)*M*L)*(a*d-b*c)) := by
  have h := Nat.prime_iff_prime_int.mp hp
  simp only [h.dvd_mul] at hs ⊢
  have h3 : (p:ℤ) ∣ 3 → (p:ℤ) ∣ 6 := fun he => dvd_trans he (by decide)
  tauto

/-- For every k the corrected coefficients give a third coordinate
whose residual has no odd prime factor congruent to two modulo three. -/
theorem avoid_all (hn : ¬∃ r : ℤ, r^3=n) (hl : L≠0) (f : Data n L z x y a b c d)
    (h : Away (6*n*(a*d-b*c)*L*m) (n-z^3)) (k : ℤ) :
    let E := obstruction n L (q a b) (a*d-b*c)
    let T := (6*n*(a*d-b*c)*L*m)*(sw E (n-z^3)+k*E)
    let u := 3*(T*L)*(a*d-b*c)
    ∃ w X Y, Data n L w X Y a b (c+u*a) (d+u*b) ∧ z ≡ w [ZMOD m] ∧ Away 0 (n-w^3) := by
  intro E T u
  have he : E≠0 := obs_nonzero hn hl _ _
  obtain ⟨w,X,Y,g,hzw⟩ := move (m:=T) (t:=u) f (dvd_refl _)
  refine ⟨w,X,Y,g,hzw.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left m _) _),?_⟩
  intro p hp h2 hodd _ hpw
  have hd := divides hp h2 g hpw
  rw [show a*(d+u*b)-b*(c+u*a)=a*d-b*c by ring] at hd
  have hu : ¬(p:ℤ) ∣ T := by
    intro ht
    have hw := (Int.ModEq.refl n).sub ((hzw.of_dvd ht).pow 3)
    have hz : (p:ℤ) ∣ n-z^3 := Int.modEq_zero_iff_dvd.mp
        (hw.trans (Int.modEq_zero_iff_dvd.mpr hpw))
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp ht with h1|h1
    · exact h p hp h2 hodd h1 hz
    have hk := (dvd_add_left (dvd_mul_of_dvd_right hd k)).mp h1
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at hk hz
    rw [sw_value he hp hd,if_pos hz] at hk
    have : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero hk
  exact distinct hp h2 (unit_step hp hu) f g (first_bad he hp hd hu) hpw

#print axioms avoid_all
end ThreeCubesResearch.PrimitiveLift

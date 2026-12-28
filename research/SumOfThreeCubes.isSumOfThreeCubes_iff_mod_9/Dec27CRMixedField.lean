import Dec27CRMixedSmall
import BinaryCubicSurjectivity

/-! No prime greater than three gives a scalar cube of a linear form. -/
namespace ThreeCubesResearch.CRMixed

variable {p : ℕ} {b n : ℤ}

theorem hessian (h : Odd b) (hp : p.Prime) (gt : 5≤p) :
    (0:ZMod p)^2≠3*1*(6*(b:ZMod p)^4) ∨
      (0:ZMod p)*(6*(b:ZMod p)^4)≠9*1*(B b:ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2,h3⟩ := CRSplit.prime_two_three hp (by omega)
  by_cases z : (b:ZMod p)=0
  · have e := congrArg (fun r : ℤ => (r:ZMod p)) (four h)
    push_cast at e
    have u : (B b:ZMod p)≠0 := by
      intro v
      simp [z,v] at e
    right
    rw [zero_mul,mul_one,show (9:ZMod p)=3*3 by ring]
    exact (mul_ne_zero (mul_ne_zero h3 h3) u).symm
  left
  rw [zero_pow (by decide : 2≠0),mul_one,show (6:ZMod p)=2*3 by ring]
  exact (mul_ne_zero h3 (mul_ne_zero (mul_ne_zero h2 h3) (pow_ne_zero _ z))).symm

theorem Plan.field (h : Plan n b) (hp : p.Prime) (gt : 5≤p) (hn : ¬(p:ℤ)∣n) :
    ∃ x y : ZMod p, x^3+6*(b:ZMod p)^4*x*y^2+(B b:ZMod p)*y^3=n := by
  have u := CRSplit.cast_ne hn
  by_cases big : 11≤p
  · let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨x,y,e⟩ := BinaryCubicValues.of_hessian big
      ((hessian h.odd hp gt).imp_right Or.inl) u
    exact ⟨x,y,by simpa [BinaryCubicValues.form] using e⟩
  have q : ∀ i : Fin 11, i.val.Prime → 5 ≤ i.val → i.val=5 ∨ i.val=7 := by decide
  rcases q ⟨p,by omega⟩ hp gt with eq|eq
  · change p=5 at eq
    subst p
    obtain ⟨x,e⟩ := (by decide : ∀ a : ZMod 5, ∃ x : ZMod 5, x^3=a) n
    exact ⟨x,0,by simp [e]⟩
  change p=7 at eq
  subst p
  have z : (b:ZMod 7)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr (h.at7 (by simpa using hn))
  have e := congrArg (fun r : ℤ => (r:ZMod 7)) (four h.odd)
  push_cast at e
  have l : (B b:ZMod 7)=2 := by
    rw [z] at e
    exact (by decide : ∀ a : ZMod 7, 4*a=1-0^6 → a=2) _ e
  obtain ⟨x,y,v⟩ := (by decide : ∀ a : ZMod 7, ∃ x y : ZMod 7, x^3+2*y^3=a) n
  exact ⟨x,y,by simpa [z,l] using v⟩

theorem Plan.unit_at (h : Plan n b) (hp : p.Prime) (gt : 5≤p)
    (hn : ¬(p:ℤ)∣n) (k : ℕ) : At b n p k := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,e⟩ := h.field hp gt hn
  have g : (F b x.val y.val:ZMod p)*1^3=n := by
    unfold F
    push_cast
    simpa only [ZMod.natCast_zmod_val,one_pow,mul_one] using e
  have h3 : ¬(p:ℤ)∣3 := fun d =>
    (CRSplit.prime_two_three hp (by omega)).2 (by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr d)
  obtain ⟨c,hc,_⟩ := Sixth.simple_cube hp h3 hn g k
  refine ⟨c*x.val,c*y.val,?_,fun dv => (hn dv).elim⟩
  convert hc using 1
  unfold F
  ring

theorem Plan.local_at (h : Plan n b) (ok : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (p : ℕ) (hp : p.Prime) (k : ℕ) : At b n p k := by
  by_cases large : 5≤p
  · by_cases d : (p:ℤ)∣n
    · exact h.level_at hp large d k
    exact h.unit_at hp large d k
  have q : ∀ i : Fin 5, i.val.Prime → i.val=2 ∨ i.val=3 := by decide
  rcases q ⟨p,by omega⟩ hp with eq|eq
  · change p=2 at eq
    subst p
    exact h.at_two k
  change p=3 at eq
  subst p
  exact h.at_three ok k

#print axioms hessian
#print axioms Plan.local_at
end ThreeCubesResearch.CRMixed

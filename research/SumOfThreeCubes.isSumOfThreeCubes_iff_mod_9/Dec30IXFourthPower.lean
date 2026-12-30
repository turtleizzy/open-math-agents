import Dec30IXOddPower

/-! The fourth-power alternative cannot occur when the reduced denominator is supported at two and three. -/
namespace ThreeCubesResearch.IX.Level

variable {a b N D m : ℕ}

lemma Smooth.tiny (h : Smooth m) (h4 : ¬ 4 ∣ m) (h3 : ¬3 ∣ m) : m≤2 := by
  by_cases h2 : 2 ∣ m
  · obtain ⟨k,rfl⟩ := h2
    have he := (h.factor (dvd_mul_left k 2)).small (by omega) (by omega)
    omega
  rw [h.small h2 h3];decide

lemma Smooth.square (h : Smooth m) : Smooth (m^2) :=
  fun p hp hd => h p hp (hp.dvd_of_dvd_pow hd)

lemma aux_mod_three (h : 3 ∣ a^2+b^2) : 3 ∣ a := by
  have h' : ∀ x y : ZMod 3, x^2+y^2=0 → x=0 := by decide
  rw [← ZMod.natCast_eq_zero_iff] at h ⊢
  exact h' a b (by simpa using h)

lemma aux_mod_four (h : 4 ∣ a^2+b^2) : 2 ∣ a := by
  have h' : ∀ x y : ZMod 4, x^2+y^2=0 → 2*x=0 := by decide
  rw [← ZMod.natCast_eq_zero_iff] at h
  have h'' : 4 ∣ 2*a := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h' a b (by simpa using h))
  omega

theorem no_four (hd : 0<D) (hn : D<a^2) (h : (a^2).Coprime D)
    (hs : Smooth D) (he : (a^2)^2 - D^2=b^4) : False := by
  have hn' : D^2<(a^2)^2 := Nat.pow_lt_pow_left hn (by decide)
  have he' : a^4=b^4+D^2 := by rw [show a^4=(a^2)^2 by ring];omega
  have hb : b^2 < a^2 := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 2
    rw [show (b^2)^2=b^4 by ring] at this
    have hpos := Nat.pow_pos hd (n:=2)
    omega
  have hm : a^2+b^2 ∣ D^2 := by
    use a^2-b^2
    rw [Nat.mul_sub]
    exact (Nat.sub_eq_of_eq_add (by nlinarith)).symm
  have h4 : ¬4 ∣ a^2+b^2 := by
    intro hf
    have h2 := dvd_trans (dvd_trans (by decide : 2 ∣ 4) hf) hm
    exact not_common h 2 Nat.prime_two (dvd_pow (aux_mod_four hf) (by decide : 2≠0))
      (Nat.prime_two.dvd_of_dvd_pow h2)
  have h3 : ¬3 ∣ a^2+b^2 := by
    intro hf
    exact not_common h 3 Nat.prime_three (dvd_pow (aux_mod_three hf) (by decide : 2≠0))
      (Nat.prime_three.dvd_of_dvd_pow (hf.trans hm))
  have h2 := (hs.square.factor hm).tiny h4 h3
  have hlt : 1<a^2 := by omega
  have ha : 2≤a := by by_contra! hh;interval_cases a <;> norm_num at hlt
  nlinarith

lemma no_triple_four (hb : ¬ 2 ∣ b) (he : (a^2)^2=D^2+3*b^4) : False := by
  have h : ∀ x y z : ZMod 8, (x^2)^2 = z^2+3*y^4 → 4*y = 0 := by decide
  have h1 : ((a:ZMod 8)^2)^2 = (D:ZMod 8)^2+3*(b:ZMod 8)^4 := by
    simpa using congrArg (fun x : ℕ => (x:ZMod 8)) he
  have h2 : 8 ∣ 4*b := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h a b D h1)
  omega

theorem fourth_power (hd : 0<D) (hn : D<N) (h : N.Coprime D)
    (hs : Smooth D) (h2 : 2 ∣ N ∨ 2 ∣ D)
    (hN : ∀ p, Nat.Prime p → p ∣ N → 2 ∣ N.factorization p)
    (h3 : ¬9 ∣ N^2-D^2)
    (h4 : ∀ p, Nat.Prime p → 3 < p → 4 ∣ (N^2-D^2).factorization p) : False := by
  obtain ⟨a,ha⟩ := pow_of_dvd (show N≠0 by omega) hN
  have h2' : ¬2 ∣ N^2-D^2 := by
    intro he
    have h0 := Nat.pow_lt_pow_left hn (show 2≠0 by decide)
    rcases h2 with h2 | h2
    · have := dvd_pow h2 (by decide : 2≠0)
      exact not_common h 2 Nat.prime_two h2 (Nat.prime_two.dvd_of_dvd_pow
        (show 2 ∣ D^2 by omega))
    have := dvd_pow h2 (by decide : 2≠0)
    exact not_common h 2 Nat.prime_two (Nat.prime_two.dvd_of_dvd_pow
      (show 2 ∣ N^2 by omega)) h2
  have hn' : D^2<N^2 := Nat.pow_lt_pow_left hn (by decide)
  by_cases h3' : 3 ∣ N^2-D^2
  · obtain ⟨m,hm⟩ := h3'
    have hm0 : m ≠ 0 := by omega
    have hm4 (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) : 4 ∣ m.factorization p := by
      have h' := h4 p hp hp3
      rw [hm,Nat.factorization_mul (by decide) hm0,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ 3 from
          fun e => hp3.not_ge (Nat.le_of_dvd (by decide) e)),zero_add] at h'
      exact h'
    obtain ⟨b,hb⟩ := useful_power hm0 (by omega) (by omega) hm4
    have hb' : ¬2 ∣ b := by
      intro hdv
      have := dvd_pow hdv (by decide : 4≠0)
      omega
    exact no_triple_four hb' (D:=D) (a:=a) (by rw [←ha];omega)
  obtain ⟨b,hb⟩ := useful_power (show N^2-D^2 ≠ 0 by omega) h2' h3' h4
  subst N
  exact no_four hd hn h hs hb

#print axioms no_four
#print axioms no_triple_four
#print axioms fourth_power

end ThreeCubesResearch.IX.Level

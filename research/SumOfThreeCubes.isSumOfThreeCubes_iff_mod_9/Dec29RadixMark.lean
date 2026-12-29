import Dec29RadixFraction

/-! Comparing a single squared coordinate between two different bases. -/
namespace ThreeCubesResearch.Radix

open XS

def Meets {b : ℕ} (x : Digits 2) (u : Digits b) : Prop :=
  ∀ r : ℕ, ∃ i j : ℕ, r ≤ i ∧ r ≤ j ∧ (2:ℤ)^r ∣ x.val i^2-u.val j^2

def Mark (n : ℤ) (p : ℕ) (x : Digits 2) : Prop :=
  ∃ b : ℕ, 0 < b ∧ 2 ∣ b ∧ p ∣ b ∧
    ∃ u v w : Digits b, Accurate u v w n ∧ Meets x u

variable {x : Digits 2} {n : ℤ}

theorem Meets.equal {b : ℕ} {u : Digits b} (h : Meets x u) (hb : 2 ∣ b) :
    (x.point (dvd_refl 2))^2=(u.point hb)^2 := by
  have he : (x.lim (dvd_refl 2))^2 = (u.lim hb)^2 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro r
    obtain ⟨i,j,hi,hj,d⟩ := h r
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^r)).mpr
      (show (↑(2^r:ℕ):ℤ) ∣ x.val i^2-u.val j^2 by simpa using d)
    rw [map_pow,map_pow,x.read _ hi,u.read _ hj]
    push_cast at eq
    exact sub_eq_zero.mp eq
  unfold Digits.point
  rw [← PadicInt.coe_pow,← PadicInt.coe_pow,he]

theorem Mark.regular {p : ℕ} (h : Mark n p x) (hp : p.Prime) (hn : ¬Represented n)
    {a : ℚ} (ha : (a:ℚ_[2])=x.point (dvd_refl 2)) : ¬ p ∣ a.den := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,hb,h₂,hp',u,v,w,acc,match₂⟩ := h
  obtain ⟨s,hx,hs⟩ := common_square u v w hn hb acc h₂ hp'
  have eq : a^2=s := by
    apply Rat.cast_injective (α:=ℚ_[2])
    rw [Rat.cast_pow,ha,match₂.equal h₂,hx]
  have hgood : ¬ p ∣ s.den := good_den (p:=p)
    ⟨(u.lim hp')^2,by rw [PadicInt.coe_pow,hs]; rfl⟩
  rw [←eq,Rat.den_pow] at hgood
  exact fun h => hgood (h.trans (dvd_pow_self _ (by decide)))

theorem last_den {p : ℕ} (hp : p.Prime) {a b c : ℚ} (ha : ¬ p ∣ a.den)
    (hb : ¬ p ∣ b.den) (h : a^3+b^3+c^3=n) : ¬ p ∣ c.den := by
  let _ : Fact p.Prime := ⟨hp⟩
  let A : ℤ_[p] := ⟨a,Padic.norm_rat_le_one ha⟩
  let B : ℤ_[p] := ⟨b,Padic.norm_rat_le_one hb⟩
  have hc : ¬p ∣ (c^3).den := by
    apply good_den (p:=p)
    refine ⟨n-A^3-B^3,?_⟩
    have e := congrArg (fun t : ℚ => (t:ℚ_[p])) h
    change ((a^3+b^3+c^3:ℚ):ℚ_[p]) = ((n:ℚ):ℚ_[p]) at e
    push_cast at e ⊢
    have ea : (A:ℚ_[p])=a := rfl
    have eb : (B:ℚ_[p])=b := rfl
    rw [ea,eb]
    linear_combination e
  rw [Rat.den_pow] at hc
  exact fun d => hc (d.trans (dvd_pow_self _ (by decide)))

#print axioms Meets.equal
#print axioms Mark.regular
#print axioms last_den

end ThreeCubesResearch.Radix

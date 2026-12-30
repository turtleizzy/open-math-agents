import Dec30QCBoxStep

/-! The square-class reduction from (b²−a²)(b²+15a²) to the box descent. -/
namespace ThreeCubesResearch.QC

namespace Box

private theorem odd_square {z : ℕ} (hz : ¬2∣z^2) : z^2 % 8 = 1 := by
  have h₀ : ∀ t : Fin 8, ¬2∣t.val^2 → t.val^2 % 8 = 1 := by decide
  have he := (Nat.mod_modEq z 8).pow 2
  exact (show (z%8)^2 % 8 = z^2 % 8 from he).symm.trans
    (h₀ ⟨z%8,by omega⟩ (fun h => hz ((he.dvd_iff (by decide : 2∣8)).mp h)))

private theorem even_square {z : ℕ} (hz : 2∣z^2) : z^2 % 16 = 0 ∨ z^2 % 16 = 4 := by
  have h₀ : ∀ t : Fin 16, 2∣t.val^2 → t.val^2 % 16 = 0 ∨ t.val^2 % 16 = 4 := by decide
  have he := (Nat.mod_modEq z 16).pow 2
  rw [← (show (z%16)^2 % 16 = z^2 % 16 from he)]
  exact h₀ ⟨z%16,by omega⟩ ((he.dvd_iff (by decide : 2∣16)).mpr hz)

private theorem twice_impossible {a b r t : ℕ} (hc : a.Coprime b)
    (hr : b^2 = 2*r^2+a^2) (ht : t^2 = r^2+8*a^2) : False := by
  have ha : ¬2∣a^2 := by
    intro h
    exact Nat.prime_two.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left h (hc.pow 2 2)) (by omega)
  have hb : ¬2∣b^2 := by omega
  have ha' := odd_square ha
  have hb' := odd_square hb
  have hr' := even_square (show 2∣r^2 by omega)
  have ht' := even_square (show 2∣t^2 by omega)
  omega

theorem integer_quartic {a b A : ℕ} (ha : 0 < a) (hA : 0 < A) (hc : a.Coprime b)
    (he : b^2 = A+a^2) (hs : IsSquare (A*(A+16*a^2))) : False := by
  have h₀ : A.Coprime (a^2) := by
    rw [← Nat.coprime_add_self_left,← he]
    exact hc.symm.pow 2 2
  have hd : A.gcd (A+16*a^2) ∣ 16 := by
    have h₁ := Nat.gcd_dvd_left A (A+16*a^2)
    exact (Nat.Coprime.of_dvd_left h₁ h₀).dvd_of_dvd_mul_right
      ((Nat.dvd_add_right h₁).mp (Nat.gcd_dvd_right _ _))
  rcases factor_two hA hs hd with h|⟨r,hr⟩
  · obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp (cancel_square hA h hs)
    obtain ⟨s,rfl⟩ := (isSquare_iff_exists_sq _).mp h
    exact impossible t ⟨s,a,
      b,Nat.pos_of_ne_zero (by intro e;rw [e] at hA;simp at hA),ha,he,ht.symm⟩
  · have hp : 0 < r := Nat.pos_of_ne_zero (by intro e;rw [e] at hr;simp at hr;omega)
    rw [hr,show 2*r^2*(2*r^2+16*a^2)=(2*r)^2*(r^2+8*a^2) by ring] at hs
    obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp
      (cancel_square (by positivity) (IsSquare.sq _) hs)
    exact twice_impossible hc (by rw [he,hr]) ht.symm

#print axioms integer_quartic

end Box

end ThreeCubesResearch.QC

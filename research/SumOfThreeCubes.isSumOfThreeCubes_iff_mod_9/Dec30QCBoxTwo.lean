import Dec30QCBoxSquare
import Mathlib.Data.Nat.ModEq

/-! The two-adic step for the curve Y² = X(X+1)(X+16) at positive X. -/
namespace ThreeCubesResearch.QC

namespace Box

private theorem mod8 :
    ∀ r b z : Fin 8,
      (r.val % 2 = 1 →
        ¬(2*r.val^2+b.val^2)*(r.val^2+8*b.val^2) ≡ z.val^2 [MOD 8]) ∧
      (b.val % 2 = 1 →
        ¬(8*r.val^2+b.val^2)*(r.val^2+2*b.val^2) ≡ z.val^2 [MOD 8]) := by
  decide +kernel

private theorem bad_odd (r b : ℕ) (hr : ¬2∣r) :
    ¬IsSquare ((2*r^2+b^2)*(r^2+8*b^2)) := by
  intro h
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp h
  have hr' := (Nat.mod_modEq r 8).pow 2
  have hb' := (Nat.mod_modEq b 8).pow 2
  have he := ((hr'.mul_left 2).add hb').mul (hr'.add (hb'.mul_left 8))
  rw [hz] at he
  exact (mod8 ⟨r%8,by omega⟩ ⟨b%8,by omega⟩ ⟨z%8,by omega⟩).1
    (by dsimp; omega) (he.trans ((Nat.mod_modEq z 8).pow 2).symm)

private theorem bad_even (r b : ℕ) (hb : ¬2∣b) :
    ¬IsSquare ((8*r^2+b^2)*(r^2+2*b^2)) := by
  intro h
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp h
  have hr' := (Nat.mod_modEq r 8).pow 2
  have hb' := (Nat.mod_modEq b 8).pow 2
  have he := ((hr'.mul_left 8).add hb').mul (hr'.add (hb'.mul_left 2))
  rw [hz] at he
  exact (mod8 ⟨r%8,by omega⟩ ⟨b%8,by omega⟩ ⟨z%8,by omega⟩).2
    (by dsimp; omega) (he.trans ((Nat.mod_modEq z 8).pow 2).symm)

private theorem bad_two {m n r : ℕ} (hm : 0 < m) (hc : m.Coprime n)
    (hn : IsSquare n) (hr : m = 2*r^2)
    (hs : IsSquare (m*((m+n)*(m+16*n)))) : False := by
  obtain ⟨b,rfl⟩ := (isSquare_iff_exists_sq _).mp hn
  have hb : ¬2∣b := by
    have h := Nat.prime_two.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left (show 2 ∣ m from ⟨r^2,hr⟩) hc)
    exact fun h₀ => h (dvd_pow h₀ (by decide : 2 ≠ 0))
  have rp : 0 < r := Nat.pos_of_ne_zero (by intro h; rw [h] at hr; simp at hr; omega)
  rw [hr,show 2*r^2*((2*r^2+b^2)*(2*r^2+16*b^2)) =
      (2*r)^2*((2*r^2+b^2)*(r^2+8*b^2)) by ring] at hs
  have hs' := cancel_square (by positivity) (IsSquare.sq (2*r)) hs
  by_cases h : 2∣r
  · obtain ⟨u,rfl⟩ := h
    rw [show (2*(2*u)^2+b^2)*((2*u)^2+8*b^2) =
        2^2*((8*u^2+b^2)*(u^2+2*b^2)) by ring] at hs'
    exact bad_even u b hb (cancel_square (by decide) (IsSquare.sq 2) hs')
  · exact bad_odd r b h hs'

theorem rational_pair {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (hs : IsSquare (n*(m*((m+n)*(m+16*n))))) :
    IsSquare m ∧ IsSquare n ∧ IsSquare ((m+n)*(m+16*n)) := by
  have hd : n.Coprime ((m+n)*(m+16*n)) :=
    ((Nat.coprime_add_self_right).mpr hc.symm).mul_right
      ((Nat.coprime_add_mul_right_right _ _ _).mpr hc.symm)
  have hns := split_square (hc.symm.mul_right hd) hs
  have hr := cancel_square hn hns hs
  have hg : m.gcd ((m+n)*(m+16*n)) ∣ 16 := by
    let g := m.gcd ((m+n)*(m+16*n))
    have hl : g ∣ m := Nat.gcd_dvd_left _ _
    have h₁ : g.Coprime (m+n) :=
      Nat.Coprime.of_dvd_left hl (Nat.coprime_self_add_right.mpr hc)
    have h₂ : g ∣ m+16*n :=
      h₁.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
    exact (Nat.Coprime.of_dvd_left hl hc).dvd_of_dvd_mul_right
      ((Nat.dvd_add_right hl).mp h₂)
  have hms := (factor_two hm hr hg).resolve_right
    (by rintro ⟨r,h⟩; exact bad_two hm hc hns h hr)
  exact ⟨hms,hns,cancel_square hm hms hr⟩

#print axioms rational_pair

end Box

end ThreeCubesResearch.QC

import Dec30QCBoxTwo

/-! The two possible square classes above a positive rational point on Y² = X(X+1)(X+16). -/
namespace ThreeCubesResearch.QC

namespace Box

private theorem three {m n : ℕ} (hc : m.Coprime n)
    (hm : IsSquare m) (hn : IsSquare n) : ¬3 ∣ m+n := by
  obtain ⟨a,rfl⟩ := (isSquare_iff_exists_sq _).mp hm
  obtain ⟨b,rfl⟩ := (isSquare_iff_exists_sq _).mp hn
  have h₀ : ∀ x y : Fin 3, 3 ∣ x.val^2 + y.val^2 → 3 ∣ x.val^2 := by decide
  have ha := (Nat.mod_modEq a 3).pow 2
  have hb := (Nat.mod_modEq b 3).pow 2
  intro h
  have h₁ := ((ha.add hb).dvd_iff (dvd_refl _)).mpr h
  have h₂ := (ha.dvd_iff (dvd_refl _)).mp
    (h₀ ⟨a%3,by omega⟩ ⟨b%3,by omega⟩ h₁)
  have h₃ := (Nat.dvd_add_right h₂).mp h
  exact Nat.prime_three.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left h₂ hc) h₃

theorem square_class_gcd {m n : ℕ} (hc : m.Coprime n)
    (hm : IsSquare m) (hn : IsSquare n) :
    (m+n).gcd (m+16*n) = 1 ∨ (m+n).gcd (m+16*n) = 5 := by
  let d := (m+n).gcd (m+16*n)
  have hd : d ∣ m+n := Nat.gcd_dvd_left _ _
  have he : d ∣ m+16*n := Nat.gcd_dvd_right _ _
  have h₁ : d.Coprime n := Nat.Coprime.of_dvd_left hd (Nat.coprime_add_self_left.mpr hc)
  have h₂ : d ∣ 15 := by
    rw [show m+16*n = m+n+15*n by ring] at he
    exact h₁.dvd_of_dvd_mul_right ((Nat.dvd_add_right hd).mp he)
  have h₃ : d.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun h => three hc hm hn (h.trans hd))).symm
  exact (Nat.dvd_prime Nat.prime_five).mp (h₃.dvd_of_dvd_mul_left h₂)

def Class (k u : ℚ) : Prop := ∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    u = x^2 ∧ u+1 = k*y^2 ∧ u+16 = k*z^2

theorem classify {u : ℚ} (hu : 0 < u) (hs : IsSquare (u*(u+1)*(u+16))) :
    Class 1 u ∨ Class 5 u := by
  obtain ⟨m,n,hm,hn,hc,he⟩ := split_fraction hu
  have h : IsSquare (n*(m*((m+n)*(m+16*n)))) := by
    apply Rat.isSquare_natCast_iff.mp
    push_cast
    have e : (n:ℚ)*(m*((m+n:ℚ)*(m+16*(n:ℚ)))) = (n^2:ℚ)^2*(u*(u+1)*(u+16)) := by
      rw [he]
      field_simp
    rw [e]
    exact (IsSquare.sq _).mul hs
  obtain ⟨h₁,h₂,h₃⟩ := rational_pair hm hn hc h
  let k := (m+n).gcd (m+16*n)
  have hk : k = 1 ∨ k = 5 := square_class_gcd hc h₁ h₂
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp h₁
  obtain ⟨b,hb⟩ := (isSquare_iff_exists_sq _).mp h₂
  obtain ⟨c,d,hcd,hdd⟩ := shared_square (by omega) h₃
  have hap : 0 < a := Nat.pos_of_ne_zero (by intro e; rw [e] at ha; simp at ha; omega)
  have hbp : 0 < b := Nat.pos_of_ne_zero (by intro e; rw [e] at hb; simp at hb; omega)
  have hcp : 0 < c := Nat.pos_of_ne_zero (by intro e; rw [e] at hcd; simp at hcd; omega)
  have hdp : 0 < d := Nat.pos_of_ne_zero (by intro e; rw [e] at hdd; simp at hdd; omega)
  have a' : (m:ℚ) = a^2 := by exact_mod_cast ha
  have b' : (n:ℚ) = b^2 := by exact_mod_cast hb
  have c' : (m:ℚ)+n = k*(c^2:ℚ) := by exact_mod_cast hcd
  have d' : (m:ℚ)+16*n = k*(d^2:ℚ) := by exact_mod_cast hdd
  have aux : Class k u := by
    refine ⟨a/(b:ℚ),c/(b:ℚ),d/(b:ℚ),by positivity,by positivity,by positivity,?_,?_,?_⟩
    · rw [he,a',b',div_pow]
    · rw [he,div_pow,← b',← mul_div_assoc,← c']
      field_simp
    · rw [he,div_pow,← b',← mul_div_assoc,← d']
      field_simp
  rcases hk with e|e
  · left; simpa [e] using aux
  · right; simpa [e] using aux

#print axioms classify

end Box

end ThreeCubesResearch.QC

import Dec30QCIncHit
import Dec30QCIncMultiple
import Dec30QCHesseHeight

/-! An explicit finite range for every integer-input incidence at a hard cube-free level. -/
namespace ThreeCubesResearch.QC

namespace Center

open GURotateSecant

variable {n p q x y u : ℤ} {h : ℚ}

theorem height (hn : Hard n) (hf : Free n) (hq : q ≠ 0) (hd : x ≠ y)
    (hi : Hit n x y u p q h) :
    IsCoprime p q ∧ (∃ k : ℤ, k ≠ 0 ∧ h=↑(q*k) ∧
      Hesse.Level n p q k ∧ Hesse.Return n p q k) ∧
    |p| ≤ 3984+164*|n| ∧ |q| ≤ 1992+82*|n| := by
  obtain ⟨hp,hv,ha⟩ := nontrivial hn hq hd hi
  obtain ⟨r,hr,he,hw⟩ := clear_hit hn hi
  have hc := coprime hf he
  obtain ⟨k,rfl⟩ := divide hf he hq
  have hk : k ≠ 0 := by intro e;exact ha (by rw [hr,e];simp)
  have h₁ : Hesse.Level n p q k := by
    unfold Hesse.Level
    linear_combination he.level
  have h₂ : Hesse.Return n p q k := by
    refine ⟨x+y,?_⟩
    unfold Hesse.det
    unfold W at hw
    linear_combination -hw
  have h₈ : ¬8∣n := hf 2 Nat.prime_two
  exact ⟨hc,⟨k,hk,hr,h₁,h₂⟩,Hesse.normalized h₁ h₈ hp hq hk hc hv h₂⟩

theorem odd_height (hn : Hard n) (hf : Free n) (hq : q ≠ 0) (hd : x ≠ y)
    (ho : ¬2∣q) (hi : Hit n x y u p q h) :
    |p| ≤ 996+164*|n| ∧ |q| ≤ 498+82*|n| := by
  obtain ⟨hp,hv,_⟩ := nontrivial hn hq hd hi
  obtain ⟨hc,⟨k,hk,_,h₁,h₂⟩,_⟩ := height hn hf hq hd hi
  have hz : n ≠ 0 := by intro e;exact hf 2 Nat.prime_two (by rw [e];exact dvd_zero _)
  exact Hesse.odd h₁ hz hp hq hk hc (Int.prime_two.coprime_iff_not_dvd.mpr ho) hv h₂

#print axioms height
#print axioms odd_height

end Center

end ThreeCubesResearch.QC

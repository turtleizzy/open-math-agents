import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Prime.Basic

/-! Square classes of two positive factors with constrained gcd. -/
namespace ThreeCubesResearch.QC

namespace Box

theorem split_fraction {q : ℚ} (hq : 0 < q) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m.Coprime n ∧ q = (m:ℚ) / n := by
  have h : 0 < q.num := Rat.num_pos.mpr hq
  refine ⟨q.num.natAbs, q.den, ?_, q.den_pos, q.reduced, ?_⟩
  · omega
  · calc
      q = (q.num:ℚ)/q.den := (Rat.num_div_den q).symm
      _ = _ := by
        rw [show (q.num:ℚ) = (q.num.natAbs:ℚ) by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg h.le]]

theorem clear_fraction {x : ℚ} {m n : ℕ} (hn : 0 < n)
    (hx : x = (m:ℚ)/n) :
    (x:ℚ)*n = m := by
  rw [hx, div_mul_cancel₀ _ (by positivity)]

theorem cancel_square {a b : ℕ} (ha : 0 < a) (hs : IsSquare a)
    (h : IsSquare (a*b)) : IsSquare b := by
  apply Rat.isSquare_natCast_iff.mp
  have hh := (Rat.isSquare_natCast_iff.mpr h).div (Rat.isSquare_natCast_iff.mpr hs)
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)] at hh
  exact hh

theorem split_square {a b : ℕ} (hc : a.Coprime b) (hs : IsSquare (a*b)) :
    IsSquare a := by
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp hs
  rw [isSquare_iff_exists_sq]
  exact exists_eq_pow_of_mul_eq_pow (by rw [gcd_eq_nat_gcd,hc.gcd_eq_one]; exact isUnit_one) hv

theorem shared_square {a b : ℕ} (ha : 0 < a) (hs : IsSquare (a*b)) :
    ∃ u v : ℕ, a = a.gcd b * u^2 ∧ b = a.gcd b * v^2 := by
  let g := a.gcd b
  let x := a / g
  let y := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hc : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg
  have ha' : g*x = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb' : g*y = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hxy : IsSquare (x*y) := by
    apply cancel_square (a:=g^2) (by positivity) (IsSquare.sq _)
    rw [show g^2*(x*y) = (g*x)*(g*y) by ring,ha',hb']
    exact hs
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp (split_square hc hxy)
  rw [mul_comm] at hxy
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp (split_square hc.symm hxy)
  exact ⟨u,v, by rw [← hu]; exact ha'.symm, by rw [← hv]; exact hb'.symm⟩

theorem factor_two {m d : ℕ} (hm : 0 < m) (hs : IsSquare (m*d))
    (hd : m.gcd d ∣ 16) : IsSquare m ∨ ∃ u : ℕ, m = 2*u^2 := by
  obtain ⟨r,_,hr,_⟩ := shared_square hm hs
  have he : m.gcd d = 1 ∨ m.gcd d = 2 ∨ m.gcd d = 4 ∨
      m.gcd d = 8 ∨ m.gcd d = 16 := by
    apply (show ∀ k : ℕ, k ∣ 16 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16 from ?_) _ hd
    intro k hk
    obtain ⟨u,hu,rfl⟩ := (Nat.dvd_prime_pow (m:=4) Nat.prime_two).mp hk
    have h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
    rcases h with h|h|h|h|h <;> subst u <;> decide
  rcases he with e|e|e|e|e <;> rw [e] at hr
  · exact Or.inl ⟨r, by rw [hr]; ring⟩
  · exact Or.inr ⟨r,hr⟩
  · exact Or.inl ⟨2*r,by rw [hr]; ring⟩
  · exact Or.inr ⟨2*r,by rw [hr]; ring⟩
  · exact Or.inl ⟨4*r,by rw [hr]; ring⟩

#print axioms shared_square
#print axioms factor_two

end Box

end ThreeCubesResearch.QC

import SquarefreeBonferroniDistribution
import SquarefreeCubicDensities

/-! The exact finite-box remainder bound for the binary cubic sieve. -/
namespace ThreeCubesResearch.SquarefreeCubicDensities
open Finset SquarefreeBonferroni

private def vals (q : ℕ) [NeZero q] : (ZMod q × ZMod q) ↪ (ℕ×ℕ) where
  toFun w := (w.1.val,w.2.val)
  inj' _x _y h := Prod.ext (ZMod.val_injective q (congrArg Prod.fst h)) (ZMod.val_injective q (congrArg Prod.snd h))

def counted (a b c d : ℤ) (X q : ℕ) := ((Ico X (2*X)) ×ˢ (Ico X (2*X))).filter
  (fun z => (q:ℤ)∣value a b c d (z.1:ℤ) (z.2:ℤ))

theorem finite_remainder (a b c d : ℤ) (X q : ℕ) [NeZero q] :
    |((counted a b c d X q).card:ℚ)-(roots q a b c d).card*((X:ℚ)/q)^2|≤
      (roots q a b c d).card*(2*((X:ℚ)/q)+1) := by
  let R := (roots q a b c d).map (vals q)
  have hg : ∀r∈R, r.1<q ∧ r.2<q := by
    intro r hr;obtain ⟨z,hz,rfl⟩ := mem_map.mp hr
    exact ⟨ZMod.val_lt _,ZMod.val_lt _⟩
  have eq : counted a b c d X q = boxHits X q R := by
    ext z
    simp only [counted,boxHits,mem_filter,and_congr_right_iff]
    intro _
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    have cast : ((value a b c d (z.1:ℤ) (z.2:ℤ) : ℤ) : ZMod q)=value a b c d (z.1:ZMod q) (z.2:ZMod q) := by
      simp [value]
    rw [cast]
    have hv : vals q ((z.1:ZMod q),(z.2:ZMod q))=(z.1%q,z.2%q) := by
      exact Prod.ext (ZMod.val_natCast q _) (ZMod.val_natCast q _)
    rw [←hv]
    change _ ↔ _∈(roots q a b c d).map _
    rw [mem_map'];simp [roots]
  rw [eq]
  simpa only [R,card_map] using distribution X q (Nat.pos_of_ne_zero (NeZero.ne _)) R hg

#print axioms finite_remainder
end ThreeCubesResearch.SquarefreeCubicDensities

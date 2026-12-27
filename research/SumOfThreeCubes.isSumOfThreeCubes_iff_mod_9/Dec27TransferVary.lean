import Dec27TransferAvoid
import Dec27TransferGood
import Dec27CRSplitCRT

/-! Moving the coefficients in a fixed residue class and avoiding a finite set. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M p : ℕ} {b g : ℤ}

theorem large_lift (x m L : ℤ) (hm : 0<m) : ∃ t : ℤ, t ≡ x [ZMOD m] ∧ L<t := by
  let v := |x|+|L|+1
  refine ⟨x+m*v,Int.modEq_iff_dvd.mpr ⟨-v,by ring⟩,?_⟩
  have hv : 0≤(m-1)*v := mul_nonneg (by omega) (by unfold v; positivity)
  unfold v at *
  nlinarith [neg_le_abs x,le_abs_self L]

theorem lift_B (B : Eis) (m : ℤ) (hm : 0<m) :
    ∃ B' : Eis, Rel m B' B ∧ B'.norm≠0 := by
  obtain ⟨x,hx,h⟩ := large_lift B.re m 0 hm
  refine ⟨⟨x,B.im⟩,⟨hx,Int.ModEq.refl _⟩,(norm_pos ?_).ne'⟩
  intro e
  exact h.ne' (congrArg QuadraticAlgebra.re e)

theorem lift_y (b : ℤ) (B : Eis) (a m : ℤ) (hm : 0<m) :
    ∃ y : ℤ, y ≡ a [ZMOD m] ∧ bad b B y ≠ 0 := by
  let L := |b*B.re^3|+|b*B.im^3|+|b*(B.re-B.im)^3|
  obtain ⟨y,hy,hl⟩ := large_lift a m L hm
  have na := abs_nonneg (b*B.re^3)
  have nb := abs_nonneg (b*B.im^3)
  have nc := abs_nonneg (b*(B.re-B.im)^3)
  have h : 1≤y := by unfold L at hl; omega
  have hc : y≤y^3 := by
    nlinarith [mul_nonneg (show 0≤y^2-1 by nlinarith) (show 0≤y by omega)]
  unfold L at hl
  have ha := neg_le_abs (b*B.re^3)
  have hb := le_abs_self (b*B.im^3)
  have he := le_abs_self (b*(B.re-B.im)^3)
  exact ⟨y,hy,mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)⟩

theorem vary (hp : p.Prime) (gt : 6<p) {m : ℤ} (hm : ¬ (p:ℤ)∣m) (a b y : ℤ) (B : Eis) :
    ∃ t : ℤ, ∀ r : ℤ, r ≡ t [ZMOD p] → ¬ (p:ℤ) ∣ (D b ⟨a+m*r,y⟩ B).norm := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := avoid hp gt b y B
  let t := ((x:ZMod p)-a)/m
  have ne : (m:ZMod p)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hm
  have e : a+m*(t.val:ℤ) ≡ x [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    unfold t
    rw [mul_div_cancel₀ _ ne]
    ring
  refine ⟨t.val,?_⟩
  intro r hr
  have u : Rel p ⟨a+m*r,y⟩ ⟨x,y⟩ :=
    ⟨((hr.mul_left m).add_left a).trans e,Int.ModEq.refl _⟩
  exact mt (u.D (Rel.refl B) b).norm.dvd_iff.mp hx

theorem lift_x (r : Range b P M) (hg : g=1 ∨ g=3)
    (a y : ℤ) (B : Eis) (L : ℤ) (hl : L≠0) :
    ∃ x : ℤ, x ≡ a [ZMOD g*M] ∧ ∀ p : ℕ, p.Prime → P<p → (p:ℤ) ∣ L →
      ¬ (p:ℤ) ∣ (D b ⟨x,y⟩ B).norm := by
  let Q (p : ℕ) (t : ℤ) := P<p → ¬ (p:ℤ) ∣ (D b ⟨a+g*M*t,y⟩ B).norm
  obtain ⟨x,R,_,_,good⟩ := CRSplit.patch L.natAbs Q (by
    intro p hp _
    by_cases gt : P<p
    · have hgm : ¬ (p:ℤ) ∣ g*M := by
        intro h
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with e|e
        · have := Nat.le_of_dvd (by omega : 0<g.natAbs) (Int.natCast_dvd.mp e)
          have := r.seven
          omega
        · exact not_le_of_gt gt ((r.primes hp).mp e)
      obtain ⟨t,ht⟩ := vary hp (by have := r.seven;omega) hgm a b y B
      exact ⟨t,1,fun i hi _ => ht i (by simpa using hi)⟩
    · exact ⟨0,0,fun _ _ he => (gt he).elim⟩)
  refine ⟨a+g*M*(x+R*0),Int.modEq_iff_dvd.mpr ⟨-(x+R*0),by ring⟩,?_⟩
  intro p hp gt d
  exact good 0 p hp (Nat.le_of_dvd (Int.natAbs_pos.mpr hl) (Int.natCast_dvd.mp d)) gt

#print axioms lift_x
#print axioms lift_y

end ThreeCubesResearch.ResidualTransfer

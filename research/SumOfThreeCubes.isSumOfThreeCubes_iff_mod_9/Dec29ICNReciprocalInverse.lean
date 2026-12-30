import Dec29AGIQuadraticInverse
import Mathlib.Data.Int.ModEq


/-! A mod-nine obstruction for the Richmond inverse equation at ±2. -/
namespace ThreeCubesResearch.ICN.Reciprocal
open ThreeCubesResearch.AGI.Quadratic

set_option maxHeartbeats 1000000

private theorem reduce_inverse {x y z w n a b c t : ℤ}
    (h : w^3-3*n*(x+y+z)*w=n*(2*n+3*(x-y)*(x+y)*(y+z)))
    (hn : n ≡ a+b+c [ZMOD 9]) (hw : w^3 ≡ t [ZMOD 9])
    (hx : x ≡ a [ZMOD 3]) (hy : y ≡ b [ZMOD 3])
    (hz : z ≡ c [ZMOD 3]) (ht : w ≡ t [ZMOD 3]) :
    t ≡ 3*((a+b+c)*(a+b+c)*t) + (a+b+c)*(2*(a+b+c)+3*((a-b)*(a+b)*(b+c))) [ZMOD 9] := by
  have hn' := hn.of_dvd (show (3:ℤ) ∣ 9 by decide)
  have hs : 3*(n*(x+y+z)*w) ≡ 3*((a+b+c)*(a+b+c)*t) [ZMOD 9] :=
    ((hn'.mul ((hx.add hy).add hz)).mul ht).mul_left'
  have hu : 3*((x-y)*(x+y)*(y+z)) ≡ 3*((a-b)*(a+b)*(b+c)) [ZMOD 9] :=
    (((hx.sub hy).mul (hx.add hy)).mul (hy.add hz)).mul_left'
  have he : w^3 = 3*(n*(x+y+z)*w) + n*(2*n+3*((x-y)*(x+y)*(y+z))) := by
    linear_combination h
  apply hw.symm.trans
  rw [he]
  exact hs.add (hn.mul ((hn.mul_left 2).add hu))

private theorem trits_check : ∀ x y z w : Fin 3,
    let a : ℤ := x.val - 1
    let b : ℤ := y.val - 1
    let c : ℤ := z.val - 1
    let t : ℤ := w.val - 1
    (a+b+c = 2 ∨ a+b+c = -2) →
    ¬ (9 : ℤ) ∣ 3*((a+b+c)*(a+b+c)*t) + (a+b+c)*(2*(a+b+c)+3*((a-b)*(a+b)*(b+c))) - t := by
  decide +kernel

theorem no_inverse_two {x y z n : ℤ} (hn : n=x^3+y^3+z^3)
    (h₂ : n % 9 = 2 ∨ n % 9 = 7)
    (h : ∃ w : ℚ, w^3-3*(n:ℚ)*(x+y+z)*w=
      n*(2*(n:ℚ)+3*(x-y)*(x+y)*(y+z))) : False := by
  obtain ⟨w,he⟩ := h
  obtain ⟨k,hk⟩ := monic (a:=3*n*(x+y+z)) (b:=n*(2*n+3*(x-y)*(x+y)*(y+z)))
      (w:=w) (by push_cast; exact he)
  rw [hk] at he
  have e : k^3-3*n*(x+y+z)*k=n*(2*n+3*(x-y)*(x+y)*(y+z)) := by
    exact_mod_cast he
  obtain ⟨a,ha,ha',ha₃,ha₉⟩ := trit x
  obtain ⟨b,hb,hb',hb₃,hb₉⟩ := trit y
  obtain ⟨c,hc,hc',hc₃,hc₉⟩ := trit z
  obtain ⟨t,ht,ht',ht₃,ht₉⟩ := trit k
  have hsum : 9 ∣ n-(a+b+c) := by omega
  have hq := reduce_inverse e (Int.modEq_iff_dvd.mpr hsum).symm
    (Int.modEq_iff_dvd.mpr ht₉).symm (Int.modEq_iff_dvd.mpr ha₃).symm
    (Int.modEq_iff_dvd.mpr hb₃).symm (Int.modEq_iff_dvd.mpr hc₃).symm
    (Int.modEq_iff_dvd.mpr ht₃).symm
  have habc : a+b+c = 2 ∨ a+b+c = -2 := by omega
  have hh := trits_check ⟨(a+1).toNat,by omega⟩ ⟨(b+1).toNat,by omega⟩
    ⟨(c+1).toNat,by omega⟩ ⟨(t+1).toNat,by omega⟩
  dsimp only at hh
  rw [show ((a+1).toNat:ℤ)-1 = a by omega,show ((b+1).toNat:ℤ)-1 = b by omega,
    show ((c+1).toNat:ℤ)-1 = c by omega,show ((t+1).toNat:ℤ)-1 = t by omega] at hh
  exact hh habc hq.dvd

#print axioms no_inverse_two
end ThreeCubesResearch.ICN.Reciprocal

import Dec30QCPatchFrequency

/-! Bounds for the sum of prime-power divisibility counts, including the tail past any cutoff. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Finset
variable {Z X s i j k n d N r g q p a b M H : ℕ} {x y : ℝ} {c t u : ℤ}

theorem tail (f : ℕ → ℕ) (hp : p.Prime) (ab : a ≤ b)
    (lim : ∀ i ∈ Ico a b, f i*p^i ≤ n) :
    (∑ i ∈ Ico a b, f i)*p^a ≤ 2*n := by
  induction ab using Nat.decreasingInduction with
  | self => simp
  | of_succ i lt ih =>
    have w := ih (fun j h => lim j (mem_Ico.mpr
      ⟨(Nat.le_succ _).trans (mem_Ico.mp h).1,(mem_Ico.mp h).2⟩))
    rw [pow_succ,← mul_assoc] at w
    have v := (Nat.mul_le_mul_left _ hp.two_le).trans w
    have d := lim i (mem_Ico.mpr ⟨le_rfl,lt⟩)
    rw [sum_eq_sum_Ico_succ_bot lt,add_mul]
    omega

theorem layers (S : Finset ℕ) (hp : p.Prime) (hs : ∀ r ∈ S, 0 < r ∧ r ≤ n)
    :
    ∑ r ∈ S, r.factorization p =
      ∑ i ∈ Ico 1 (Nat.log p n+1), (multiples S (p^i)).card := by
  let J := Ico 1 (Nat.log p n+1)
  have h (r : ℕ) (hr : r ∈ S) :
      r.factorization p = ∑ i ∈ J, if p^i ∣ r then (1:ℕ) else 0 := by
    obtain ⟨pr,lr⟩ := hs r hr
    have top : r.factorization p ≤ Nat.log p n := by
      by_contra! bad
      have x := (hp.pow_dvd_iff_le_factorization pr.ne').mpr
        (show Nat.log p n+1 ≤ r.factorization p from bad)
      exact (Nat.lt_pow_succ_log_self hp.one_lt n).not_ge ((Nat.le_of_dvd pr x).trans lr)
    have e : J.filter (fun i => p^i ∣ r)=Ico 1 (r.factorization p+1) := by
      ext i
      simp only [J,mem_filter,mem_Ico,hp.pow_dvd_iff_le_factorization pr.ne']
      omega
    rw [sum_boole,e,Nat.card_Ico,Nat.cast_id]
    omega
  rw [sum_congr rfl h,sum_comm]
  simp only [sum_boole,multiples,Nat.cast_id,J]

theorem floor_gain (sp : 0 < s) (st : s ≤ X) (d : a*s ≤ 40*n) :
    a*X ≤ 80*n*(X/s) := by
  have e := Nat.lt_div_mul_add (a:=X) sp
  have e1 := Nat.div_pos st sp
  have e2 := Nat.mul_le_mul_right s e1
  change 1 * s ≤ X / s * s at e2
  rw [one_mul] at e2
  calc
    a*X ≤ a*(2*(X/s*s)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(a*s)*(X/s) := by ring
    _ ≤ 2*(40*n)*(X/s) := by gcongr
    _ = _ := by ring

#print axioms tail
#print axioms layers

end
end Patch

end ThreeCubesResearch.QC

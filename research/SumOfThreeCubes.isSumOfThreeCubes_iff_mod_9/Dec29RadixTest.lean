import Dec29RadixPair
import Dec29RadixLower

/-! A short weighted congruence at each odd prime in place of any absolute digit bound. -/
namespace ThreeCubesResearch.Radix

open XS

variable {n : ℤ} {x y z : Digits 2}

def Test (p : ℕ) (x y : Digits 2) : Prop :=
  ∀ H : ℤ, 0 < H → ∃ (r : ℕ) (c d h : ℤ), Weights p c d ∧
    (2:ℤ)^r ∣ c*x.val r^2+d*y.val r^2-h ∧ H*(|c| +|d| +|h|) < 2^r

theorem simple_weights {p : ℕ} (hp : p.Prime) : Weights p 1 p := by
  have h : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨h.not_dvd_one,dvd_refl _,?_⟩
  intro e
  rw [pow_two] at e
  have he : (p:ℤ)*p ∣ (p:ℤ)*1 := by simpa using e
  exact h.not_dvd_one ((mul_dvd_mul_iff_left h.ne_zero).mp he)

theorem obstruction (hn : ¬ Represented n) (acc : Accurate x y z n) :
    ∃ (p : ℕ) (H : ℤ), p.Prime ∧ p≠2 ∧ 0 < H ∧
      ∀ (r : ℕ) (c d h : ℤ), Weights p c d →
        (2:ℤ)^r ∣ c*x.val r^2+d*y.val r^2-h →
        (2:ℤ)^r ≤ H*(|c| +|d| +|h|) := by
  obtain ⟨a,b,p,hp,ne,ha,hb,bad⟩ := pair_obstruction hn acc
  have pos : 0 ≤ height a b := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  refine ⟨p,height a b+1,hp,ne,by omega,?_⟩
  intro r c d h w e
  refine (lower ha hb hp bad w e).trans (mul_le_mul_of_nonneg_right (by omega) ?_)
  exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

theorem scalar_criterion (n : ℤ) :
    Represented n ↔ ∃ x y z : Digits 2, Accurate x y z n ∧
      ∀ p : ℕ, p.Prime → p≠2 → Test p x y := by
  constructor
  · rintro ⟨a,b,c,e⟩
    refine ⟨_,_,_,constant_accurate 2 e,?_⟩
    intro p hp _ H _
    let h : ℤ := a^2+p*b^2
    obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (H*(|1| +|(p:ℤ)| +|h|)) (by decide : (1:ℤ)<2)
    exact ⟨r,1,p,h,simple_weights hp,by simp [constant,h],hr⟩
  rintro ⟨x,y,z,acc,tests⟩
  by_contra hn
  obtain ⟨p,H,hp,ne,pos,h⟩ := obstruction hn acc
  obtain ⟨r,c,d,t,w,e,lt⟩ := tests p hp ne H pos
  exact (h r c d t w e).not_gt lt

#print axioms obstruction
#print axioms scalar_criterion

end ThreeCubesResearch.Radix

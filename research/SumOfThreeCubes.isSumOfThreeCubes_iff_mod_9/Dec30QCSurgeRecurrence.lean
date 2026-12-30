import Dec30QCSurgeOutside

/-! Simultaneous recurrent polynomial-width intervals reaching exponents arbitrarily close to two thirds. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}
theorem recurrence (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T S) (kp : 100 ≤ k) (j : ℕ) : ∃ b, j ≤ b ∧ Clear T S k b := by
  obtain ⟨c,g⟩ := eventually_atTop.1 (starts row s no f k)
  obtain ⟨a,b,e⟩ := laws row s no f (max 700000 (max c (max j (3*k+120))))
  obtain ⟨d,y,t⟩ := select e s f (by omega) (by omega) kp (fun d w => g d (by omega))
  exact ⟨d,by omega,t⟩

theorem uniform (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T S) (kp : 100 ≤ k) (j : ℕ) :
    ∃ b, j ≤ b ∧ ∀ q, Supported S q → 2^((3*k+110)*b) ≤ q → q ≤ 2^((3*k+120)*b) →
      ∀ v : Vec, v ≠ 0 → Seven.parallel q v (T q) → (q:ℤ)^(2*k) < sz v^(3*k+120) := by
  obtain ⟨b,l,g⟩ := recurrence row s no f kp j
  refine ⟨b,l,?_⟩
  intro q w t u v z y
  have e : (q:ℤ) ≤ (2:ℤ)^((3*k+120)*b) := by exact_mod_cast u
  rw [show (3*k+110)*b=3*(k*b)+110*b by ring] at t
  rw [show (3*k+120)*b=3*(k*b)+120*b by ring] at u
  apply (pow_le_pow_left₀ (by positivity) e (2*k)).trans_lt
  rw [← pow_mul,show (3*k+120)*b*(2*k)=2*(k*b)*(3*k+120) by ring,pow_mul]
  exact pow_lt_pow_left₀ (g _ w t u _ z y) (by positivity) (by omega)

theorem criterion (row : Row n T) (s : Slow 1 3 T) (f : Active T S) (kp : 100 ≤ k)
    (v : ∀ᶠ b in atTop, ∃ q, Supported S q ∧ 2^((3*k+110)*b) ≤ q ∧
      q ≤ 2^((3*k+120)*b) ∧ ∃ w : Vec, w ≠ 0 ∧ Seven.parallel q w (T q) ∧
        sz w^(3*k+120) ≤ (q:ℤ)^(2*k)) : IsSumOfThreeCubes n := by
  by_contra no
  obtain ⟨a,h⟩ := eventually_atTop.1 v
  obtain ⟨b,l,u⟩ := uniform row s no f kp a
  obtain ⟨q,y,t,m,W,z,d,g⟩ := h b l
  exact (u q y t m W z d).not_ge g

#print axioms recurrence
#print axioms uniform
#print axioms criterion

end
end Surge

end ThreeCubesResearch.QC

import Dec30QCRimWitness

/-! Polynomial lower bounds on simultaneous intervals for every finite set of irrational local points. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem scales (big : 700000 ≤ a) (ka : 6*k+1 ≤ a) :
    10000*(a+k*a^2)+6*k+3 ≤ a^4 := by
  have c : k*a^2 ≤ a^3 := by
    rw [pow_succ' a 2]
    exact Nat.mul_le_mul_right _ (by omega)
  have s : a ≤ a^3 := le_self_pow₀ (by omega) (by decide)
  have t : 700000*a^3 ≤ a^4 := by
    rw [pow_succ' a 3]
    exact Nat.mul_le_mul_right _ big
  omega

theorem choice (e : Laws n T S a) (s : Slow 1 3 T) (f : Active T S)
    (big : 700000 ≤ a) (ka : 6*k+1 ≤ a) :
    ∃ b, a ≤ b ∧ Interval T S k b := by
  have l : a ≤ a^2 := le_self_pow₀ e.pos (by decide)
  have u : a^2 ≤ a^4 := pow_le_pow_right₀ e.pos (by decide)
  by_cases j : Interval T S k (a^2)
  · exact ⟨_,l,j⟩
  by_cases d : Interval T S k (a^4)
  · exact ⟨_,l.trans u,d⟩
  obtain ⟨p,U,x,y,_⟩ := witness big ka le_rfl u j
  obtain ⟨q,v,w,t,z⟩ := witness big ka u le_rfl d
  obtain ⟨W,r,L,h⟩ := terminal e s f x w (e.flat _ _ _ _ y t)
  have m : 2^((3*k+1)*a^4) ≤ r := by
    apply lower w h
    rw [show (3*k+1)*a^4+k*a^4=(4*k+1)*a^4 by ring]
    exact z
  obtain ⟨b,g,hb⟩ := L.after e (by omega) (scales big ka) m
  exact ⟨b,(l.trans u).trans g,hb⟩

theorem recurrence (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T S) (k j : ℕ) : ∃ b, j ≤ b ∧ Interval T S k b := by
  obtain ⟨a,b,e⟩ := laws row s no f (max 700000 (max j (6*k+1)))
  obtain ⟨c,l,h⟩ := choice e s f (by omega) (by omega : 6*k+1 ≤ a)
  exact ⟨c,by omega,h⟩

#print axioms scales
#print axioms choice
#print axioms recurrence
end
end Rim

end ThreeCubesResearch.QC

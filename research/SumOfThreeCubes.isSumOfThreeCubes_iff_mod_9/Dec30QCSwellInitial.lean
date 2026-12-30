import Dec30QCSwellSpot

/-! The primitive terminal modulus dominates the quadratic schedule by a large fixed factor. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def firstBound (G a : ℕ) := a+2*(a*(G*(a+100)))

theorem length (g : 0 < G) (p : 100 ≤ a) :
    120000*firstBound G a ≤ G*(far a+100) := by
  have u : a ≤ G*a^2 :=
    (le_self_pow₀ (by omega) (by decide : (2:ℕ) ≠ 0)).trans (Nat.le_mul_of_pos_left _ g)
  have t : a*(G*(a+100)) ≤ 2*(G*a^2) := by
    rw [show 2*(G*a^2)=a*(G*(2*a)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  rw [show G*(far a+100)=100000000*(G*a^2)+100*G by unfold far;ring]
  unfold firstBound
  omega

theorem begin_pair (e : Laws n T S a) (s : Slow 1 3 T) (f : Active T S)
    (g : 1400000 ≤ G) (p : 120 ≤ a) (m : 160000000000000000*G ≤ a)
    (x : ¬ Wide T S G a) (y : ¬ Wide T S G (far a)) :
    ∃ W r, Last n T S r (firstBound G a) W ∧ 2^(G*(far a+100)^2) ≤ r := by
  obtain ⟨i,U,u⟩ := block x le_rfl (by omega)
  obtain ⟨j,V,v⟩ := block y le_rfl (by omega)
  have z := e.flat _ _ _ _ (spot g p le_rfl (far_ge e.pos) m u)
    (spot g p (far_ge e.pos) le_rfl m v)
  obtain ⟨W,r,b,h⟩ := terminal e s f u.obs v.obs z
  refine ⟨W,r,b,lower v.obs h ?_⟩
  apply le_trans _ v.low
  apply Nat.pow_le_pow_right (by decide)
  rw [show G*(far a+100)^2=far a*(G*(far a+100))+100*(G*(far a+100)) by ring]
  omega

#print axioms length
#print axioms begin_pair
end
end Swell

end ThreeCubesResearch.QC

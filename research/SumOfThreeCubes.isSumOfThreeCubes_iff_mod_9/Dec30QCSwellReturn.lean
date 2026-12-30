import Dec30QCSwellInitial

/-! A square-root sized logarithmic loss on simultaneous intervals for every active support. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem choose_interval (e : Laws n T S a) (s : Slow 1 3 T) (f : Active T S)
    (g : sizeCost S G) (p : 120 ≤ a) (m : 160000000000000000*G ≤ a)
    (u : ∀ b, a ≤ b → ∀ i, 100*(mass S*reachCost i) ≤ b → Start n T S i b) :
    ∃ k, a ≤ k ∧ Wide T S G k := by
  have gp := cost_le f g
  have w := far_ge e.pos
  by_cases x : Wide T S G a
  · exact ⟨a,le_rfl,x⟩
  by_cases y : Wide T S G (far a)
  · exact ⟨_,w,y⟩
  obtain ⟨N,r,t,lo⟩ := begin_pair e s f (by omega) p m x y
  obtain ⟨k,i,l,k0,i0,d,h⟩ := locate (by omega : 0 < G) lo
  have b0 := bfloor (by omega : 1 ≤ G) k
  have prior := w.trans (l.trans b0)
  have init := u _ prior i (variable_bound g i0)
  have ss := (length (by omega : 0 < G) (by omega : 100 ≤ a)).trans
    (Nat.mul_le_mul_left G (Nat.add_le_add_right l 100))
  have fr : Frame n T S a (G*(k+100)) i (firstBound G a) r N :=
    ⟨init.ready,e,t,by omega,by unfold firstBound;omega,ss,d,h⟩
  by_cases z : Wide T S G k
  · exact ⟨_,w.trans l,z⟩
  obtain ⟨q,V,v⟩ := block z k0 i0
  exact ⟨_,prior,adjacent fr init G (by omega) (by rw [mul_comm 8 G];exact Nat.mul_le_mul_left _ (by omega)) v⟩

theorem wide (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T S) (g : sizeCost S G) (j : ℕ) :
    ∃ k, j ≤ k ∧ Wide T S G k := by
  obtain ⟨c,h⟩ := eventually_atTop.1 (start_many row s no f)
  obtain ⟨a,p,e⟩ := laws row s no f (max 120 (max (160000000000000000*G) (max c j)))
  obtain ⟨d,l,u⟩ := choose_interval e s f g (by omega) (by omega) (fun b m => h b (by omega))
  exact ⟨d,by omega,u⟩

#print axioms choose_interval
#print axioms wide
end
end Swell

end ThreeCubesResearch.QC

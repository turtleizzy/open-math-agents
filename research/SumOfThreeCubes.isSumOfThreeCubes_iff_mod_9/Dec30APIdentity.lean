import Dec30APResidue

/-! Pointwise inclusion and exclusion in the three cubic residue classes. -/
namespace ThreeCubesResearch.AP

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open CubeDetect
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {u' : ℤ} {T : List ℤ}

def Forced (T : List ℤ) (p : ℕ) : Prop :=
  ∀ u ∈ T, Local p u

def Event (L : ℕ) (T : List ℤ) (m : ℤ) (p : ℕ) : Prop :=
  Detect L m p ∧ Forced T p

theorem event_iff (h : Nat.Prime p) (i : L ∣ p-1) (y : Forced T p) :
    Event L T m p ↔ ¬Local p m := by
  simp [Local,Event,Detect,h,i,y]

theorem flags (i j : ℕ) :
    (if 3 ∣ i then (0:ℝ) else 1) + (if 3 ∣ i+j then (0:ℝ) else 1) +
      (if 3 ∣ i+2*j then (0:ℝ) else 1) - 2*(if 3 ∣ j then (0:ℝ) else 1) =
        3*(if 3 ∣ j ∧ ¬3 ∣ i then (1:ℝ) else 0) := by
  split_ifs <;> norm_num1
  all_goals
    have t : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
    have y : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
    rcases t with t|t|t <;> rcases y with y|y|y <;> omega

theorem identity (d : 3 ∣ L) (a : (m:ZMod p)≠0) (b : (u':ZMod p)≠0) :
    flag (Event L T m) p + flag (Event L T (m*u')) p + flag (Event L T (m*u'^2)) p -
      2*flag (Event L T u') p = 3*flag (Event L (u'::T) m) p := by
  by_cases v : Nat.Prime p ∧ L ∣ p-1 ∧ Forced T p
  · obtain ⟨h,i,y⟩ := v
    let : Fact p.Prime := ⟨h⟩
    obtain ⟨r,t,x,z,f,g⟩ := residue (d.trans i) a b
    have l : Event L (u'::T) m p ↔ Local p u' ∧ ¬Local p m := by
      simp [Event,Detect,h,i,Forced] at *
      unfold Local at *
      tauto
    simp only [flag,l,event_iff h i y,Int.cast_mul,Int.cast_pow,x,z,f,g,ite_not]
    exact flags r t
  have w (c : ℤ) : ¬Event L T c p := fun e => v ⟨e.1.1,e.1.2.1,e.2⟩
  have u : ¬Event L (u'::T) m p :=
    fun e => v ⟨e.1.1,e.1.2.1,fun q k => e.2 q (List.mem_cons_of_mem _ k)⟩
  simp [flag,w,u]

#print axioms identity
end

end ThreeCubesResearch.AP

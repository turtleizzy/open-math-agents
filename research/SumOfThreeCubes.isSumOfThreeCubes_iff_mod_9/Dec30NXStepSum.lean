import Dec30NXStepPrime

/-! A lower bound for the quadratic character sum of a polynomial with an odd root. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

variable {p : ℕ} [hp : Fact p.Prime] {a b t d : ℕ}

noncomputable def zeros (f : (ZMod p)[X]) :=
  Finset.univ.filter (fun x => f.eval x=0)

noncomputable def totalChar (f : (ZMod p)[X]) :=
  ∑ x : ZMod p, quadraticChar (ZMod p) (f.eval x)

theorem zeros_bound {f : (ZMod p)[X]} (i : f≠0) : (zeros f).card≤f.natDegree := by
  have j : zeros f ⊆ f.roots.toFinset := by
    intro x e
    exact Multiset.mem_toFinset.mpr ((mem_roots i).mpr (Finset.mem_filter.mp e).2)
  exact (Finset.card_le_card j).trans
    ((Multiset.toFinset_card_le _).trans f.card_roots')

theorem formula (f : (ZMod p)[X]) :
    totalChar f+2*(minus f).card+(zeros f).card=(p:ℤ) := by
  calc
    _ = ∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x)+
        2*(if quadraticChar (ZMod p) (f.eval x)= -1 then 1 else 0)+
          (if f.eval x=0 then 1 else 0)) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
        Finset.sum_boole,Finset.sum_boole]
      rfl
    _ = ∑ _x : ZMod p, (1:ℤ) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : f.eval x=0
      · simp [h]
      rcases quadraticChar_dichotomy h with j|j <;> simp [h,j]
    _ = _ := by simp [ZMod.card]

theorem lower (q : p≠2) (v : 2*a+d<p) (r : t*(a+b+t*d+1)<2*a*b) (l : t≤p)
    (s : t+1=2*b) (f : (ZMod p)[X]) (w : f.natDegree≤d) (j : OddRoot f) :
    -((2+2*(d:ℤ))*p) ≤ (t:ℤ)*totalChar f := by
  have i : f≠0 := by
    rintro h
    obtain ⟨z,e⟩ := j
    simp [h] at e
  have z := (zeros_bound i).trans w
  have e := minus_bound q v r l f w j
  have e' : ((minus f).card:ℤ)*t ≤ a+(p:ℤ)*b+((p/2:ℕ):ℤ)*d := by exact_mod_cast e
  have x : (t:ℤ)*(zeros f).card ≤ (p:ℤ)*d := by exact_mod_cast Nat.mul_le_mul l z
  have y : 2*((p/2:ℕ):ℤ)*d ≤ (p:ℤ)*d := by exact_mod_cast Nat.mul_le_mul_right d (by omega : 2*(p/2)≤p)
  have g : ((t:ℤ)+1)*p = 2*(b:ℤ)*p := by exact_mod_cast congrArg (fun n => n*p) s
  have t' : 2*(a:ℤ)≤p := by omega
  linarith only [e',x,y,g,t',congrArg (fun n : ℤ => n*t) (formula f)]

#print axioms lower

end Step

end ThreeCubesResearch.NX

import Dec30APShift

/-! Any prescribed additive character can be realized on a finite list by a prime with long Pell periods. -/
namespace ThreeCubesResearch.AP

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open CubeDetect
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {u' : ℤ} {T : List ℤ}

variable {f g : ℤ → ZMod 3} {x y : ℤ}

open Monitor
variable {U : Finset ℤ} {H R : ℕ}

theorem weaker (h : Strong R p) (i : H≤ R) : Strong H p := by
  refine ⟨h.1,i.trans_lt h.2.1,fun L a b => h.2.2.1 L a (b.trans i),h.2.2.2.1,?_⟩
  intro x n v j e l
  exact lt_of_le_of_lt (Nat.mul_le_mul_right p
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3000 (Nat.factorial_le i)) 2))
    (h.2.2.2.2 x n (v.trans i) j e l)

theorem extend_mark (a : Mark f) (k : 0 ∉ U) :
    ∃ g m, Mark g ∧ m≠0 ∧ g m≠0 ∧ ∀ x ∈ U, g x=f x := by
  by_cases l : ∃ m ∈ U, f m≠0
  · obtain ⟨m,h,v⟩ := l
    exact ⟨f,m,a,by rintro rfl; contradiction,v,fun _ _ => rfl⟩
  push Not at l
  obtain ⟨p,j,r⟩ := Nat.exists_infinite_primes (U.sup Int.natAbs+1)
  refine ⟨ord p,p,ord_mark p,by exact_mod_cast r.ne_zero,?_,?_⟩
  · simp [ord,r.factorization_self]
  intro x i
  have e : 0< x.natAbs := Int.natAbs_pos.mpr (by rintro rfl; contradiction)
  have u := le_sup (f:=Int.natAbs) i
  rw [l _ i,ord,Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt e
    (by omega : x.natAbs< p)),Nat.cast_zero]

theorem realize (a : Mark f) (k : 0 ∉ U) (H : ℕ) :
    ∃ p : ℕ, Strong H p ∧ ∀ x ∈ U, (x:ZMod p)≠0 ∧ (Local p x ↔ f x=0) := by
  obtain ⟨g,m,b,n,w,r⟩ := extend_mark a k
  let T := (U.image (twist g m)).toList
  have v (x) (i : x ∈ T) : x≠0 ∧ g x=0 := by
    obtain ⟨y,j,rfl⟩ := mem_image.mp (mem_toList.mp i)
    exact twist_good b n w (by rintro rfl; contradiction)
  have y := b.out n w v
  obtain ⟨p,h,i,e⟩ := AP.find (H+U.sup Int.natAbs) (fun u => (v 0 u).1 rfl) y
  let : Fact p.Prime := ⟨h.1⟩
  refine ⟨p,weaker h (by omega),?_⟩
  intro x j
  have l := h.2.1
  have z := le_sup (f:=Int.natAbs) j
  have t : (x:ZMod p)≠0 := PellGrid.away (by rintro rfl; contradiction) (by omega)
  rw [←r _ j]
  exact ⟨t,twist_iff (m:=m) (fun ⟨w,l⟩ => e w l) t (i _ (mem_toList.mpr
    (mem_image_of_mem (twist g m) j)))⟩

#print axioms realize
end

end ThreeCubesResearch.AP

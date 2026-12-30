import Dec30APRealize

/-! A three-way average eliminates more than two thirds of any positive weight on noncube labels. -/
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

variable {W : ℤ → ℝ}

def mass (U : Finset ℤ) (W : ℤ → ℝ) (f : ℤ → ZMod 3) : ℝ :=
  ∑ x ∈ U, if f x=0 then W x else 0

theorem triple (a b : ZMod 3) (w : ℝ) :
    (if a=0 then w else 0)+(if a+b=0 then w else 0)+(if a-b=0 then w else 0) =
      (if b=0 then if a=0 then 3*w else 0 else w) := by
  have r : ∀ x y : ZMod 3,
      (if x=0 then 1 else 0)+(if x+y=0 then 1 else 0)+(if x-y=0 then 1 else 0) =
      (if y=0 then if x=0 then (3:ℕ) else 0 else 1) := by decide
  have t := congrArg (fun n : ℕ => (n:ℝ)*w) (r a b)
  split_ifs at t ⊢ <;> norm_num at t ⊢ <;> linarith

theorem avg (U : Finset ℤ) (W : ℤ → ℝ) (f g : ℤ → ZMod 3) :
    mass U W f+mass U W (fun x => f x+g x)+mass U W (fun x => f x-g x) =
      3*mass (U.filter (fun x => g x=0)) W f +
        ∑ x ∈ U.filter (fun x => ¬g x=0), W x := by
  rw [mass,mass,mass,mass,←sum_add_distrib,←sum_add_distrib,
    sum_filter,sum_filter,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [triple]
  split_ifs <;> simp_all

theorem average (v : ∀ x ∈ U, Noncube x) (r : ∀ x ∈ U, 0< W x) (h : U.Nonempty) :
    ∃ f, Mark f ∧ 3*mass U W f<∑ x ∈ U, W x := by
  induction U using Finset.strongInductionOn
  next U ih =>
    obtain ⟨x,i⟩ := h
    obtain ⟨g,b,t⟩ := separates (v x i)
    let V := U.filter (fun x => g x=0)
    have s : V ⊂ U := ⟨filter_subset _ _,fun k => t (mem_filter.mp (k i)).2⟩
    by_cases a : V.Nonempty
    · obtain ⟨f,j,l⟩ := ih V s (fun x u => v x (s.1 u)) (fun x u => r x (s.1 u)) a
      have c := avg U W f g
      have y := sum_filter_add_sum_filter_not U (fun x => g x=0) W
      unfold V at l
      by_contra! k
      linarith only [l,c,y,k f j,k _ (j.add b),k _ (j.sub b)]
    have m : mass U W g=0 := by
      unfold mass
      rw [←sum_filter,show U.filter (fun x => g x=0)=∅ from not_nonempty_iff_eq_empty.mp a,
        sum_empty]
    exact ⟨g,b,by rw [m,mul_zero]; exact sum_pos r ⟨x,i⟩⟩

#print axioms average
end

end ThreeCubesResearch.AP

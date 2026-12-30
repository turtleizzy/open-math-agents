import Dec30APIdentity

/-! A rational dependence forces the corresponding detecting event to be eventually empty. -/
namespace ThreeCubesResearch.AP

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open CubeDetect
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {u' : ℤ} {T : List ℤ}

def Outside : List ℤ → ℤ → Prop
  | [],m => Noncube m
  | a::t,m => Outside t m ∧ Outside t (m*a) ∧ Outside t (m*a^2)

theorem Outside.non (h : Outside T m) : Noncube m := by
  induction T with
  | nil => exact h
  | cons u t ih => exact ih h.1

theorem rational {m : ℤ} (r : ¬Noncube m) :
    ∀ᶠ p : ℕ in atTop, Nat.Prime p → Local p m := by
  unfold Noncube at r
  push Not at r
  obtain ⟨y,e⟩ := r
  have d : (y.den:ℚ)≠0 := by exact_mod_cast y.den_ne_zero
  have f : y.num^3=m*(y.den:ℤ)^3 := by
    rw [←y.num_div_den,div_pow] at e
    exact_mod_cast (div_eq_iff (pow_ne_zero 3 d)).mp e
  filter_upwards [eventually_gt_atTop y.den] with p b h
  let : Fact p.Prime := ⟨h⟩
  have t : ((y.den:ℤ):ZMod p)≠0 := PellGrid.away (by exact_mod_cast y.den_ne_zero)
    (by simpa using b)
  refine ⟨(y.num:ZMod p)/(y.den:ℤ),?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero _ t)]
  simpa only [Int.cast_pow,Int.cast_mul] using congrArg (fun z : ℤ => (z:ZMod p)) f

theorem Local.remove [Fact p.Prime] {x y : ZMod p} (b : y≠0)
    (z : Local p y) (w : Local p (x*y)) : Local p x := by
  obtain ⟨u,r⟩ := z
  obtain ⟨v,t⟩ := w
  exact ⟨v/u,by rw [div_pow,t,r,mul_div_cancel_right₀ _ b]⟩

theorem dependent (n : 0 ∉ T) (v : ¬Outside T m) :
    ∀ᶠ p : ℕ in atTop, Nat.Prime p → Forced T p → Local p m := by
  induction T generalizing m with
  | nil =>
    filter_upwards [rational v] with p z h _
    exact z h
  | cons a t ih =>
    have an : (0:ℤ)≠a := by intro e; apply n; simp [e]
    have tn : 0 ∉ t := fun v => n (List.mem_cons_of_mem _ v)
    rw [Outside] at v
    by_cases r : Outside t m
    · have au : a≠0 := Ne.symm an
      by_cases k : Outside t (m*a)
      · filter_upwards [ih tn (m:=m*a^2) (fun q => v ⟨r,k,q⟩),eventually_gt_atTop a.natAbs]
          with p y j h l
        let : Fact p.Prime := ⟨h⟩
        obtain ⟨w,e⟩ := l a (by simp)
        apply Local.remove (pow_ne_zero 2 (PellGrid.away au j)) ⟨w^2,by rw [←e]; ring⟩
        simpa only [Int.cast_mul,Int.cast_pow] using y h (fun u z => l u (List.mem_cons_of_mem _ z))
      filter_upwards [ih tn k,eventually_gt_atTop a.natAbs] with p y j h l
      let : Fact p.Prime := ⟨h⟩
      apply Local.remove (PellGrid.away au j) (l a (by simp))
      simpa only [Int.cast_mul] using y h (fun u z => l u (List.mem_cons_of_mem _ z))
    filter_upwards [ih tn r] with p y h l
    exact y h (fun u z => l u (List.mem_cons_of_mem _ z))

#print axioms dependent
end

end ThreeCubesResearch.AP

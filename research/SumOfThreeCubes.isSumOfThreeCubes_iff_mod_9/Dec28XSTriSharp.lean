import Dec28XSTriHighTail

/-! Starting-depth ratio approaching four thirds for any admissible target.
Each requested precision is allowed its own row of balanced representatives. -/

namespace ThreeCubesResearch.XS.Tri

def Sharp (n : ℤ) : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ m : ℕ, Strong n ((4*k+5)*m+C) (3*(k+1)*m+1)

theorem Sharp.neg {n : ℤ} (h : Sharp n) : Sharp (-n) := by
  intro k
  obtain ⟨C,g⟩ := h k
  exact ⟨C,fun m => (g m).neg⟩

theorem triple_sharp {n : ℤ} (h : 9∣n-3) : Sharp n := by
  obtain ⟨t,e,s⟩ := get_seed (n:=n) (a:=2) (r:=1)
    (by omega) (by decide) (by decide) (by norm_num; omega)
  intro k
  obtain ⟨w⟩ := taylor (k+2) (by omega)
  obtain ⟨d,u,base,unit⟩ := order_three w.nz
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (loss (k+2) (allowance 2 t) (2*t^2))
    (by decide : (1:ℤ)<3)
  let M₀ := c+d+e+3
  refine ⟨(4*k+5)*M₀+(k+2)*c+d+1,?_⟩
  intro m
  let M := m+M₀
  have pm := Nat.le_mul_of_pos_left M (show 0<k+1 by omega)
  obtain ⟨x,y,p⟩ := s.solve (D:=2*((k+1)*M)) (N:=n)
    (by dsimp [M,M₀] at pm ⊢; omega) (by rw [sub_self]; exact dvd_zero _)
  have g := high_pair w base unit p (by dsimp [M,M₀]; omega) hc
  exact g.weaken (le_of_eq (by unfold M; ring))
    (by have a := Nat.mul_le_mul_left (3*(k+1)) (by omega : m≤M)
        rw [←Nat.mul_assoc]
        omega)

theorem sharp_rate (n : ℤ) : Admissible n ↔ Sharp n := by
  constructor
  · intro h
    unfold Admissible Int.ModEq at h
    by_cases p : 9∣n-3
    · exact triple_sharp p
    by_cases q : 9∣-n-3
    · simpa using (triple_sharp q).neg
    obtain ⟨C,c⟩ := near_start (n:=n) (by omega)
    intro k
    refine ⟨C,fun m => (c (3*(k+1)*m)).weaken ?_ le_rfl⟩
    nlinarith
  · intro s
    obtain ⟨C,c⟩ := s 0
    obtain ⟨x,y,z,g⟩ := c 1
    exact admissible_of_level ((pow_dvd_pow (3:ℤ) (by omega : 2≤C+5+(3*(0+1)*1+1))).trans
      (g (C+5) (by omega)))

#print axioms triple_sharp
#print axioms sharp_rate
end ThreeCubesResearch.XS.Tri

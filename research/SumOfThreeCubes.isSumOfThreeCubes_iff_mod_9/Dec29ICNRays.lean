import Dec29ICNWeight

/-! Two sequences of adjacent unimodular cones. -/
namespace ThreeCubesResearch.ICN
namespace Part

def left : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | j+1 => (3*(left j).1-(left j).2,(left j).1)

theorem left_succ (j : ℕ) :
    left (j+1) = (3*(left j).1-(left j).2,(left j).1) := rfl

def right (j : ℕ) : ℤ × ℤ :=
  ((left j).1-2*(left j).2,(left j).1-(left j).2)

theorem right_succ (j : ℕ) :
    right (j+1) = ((right j).2,3*(right j).2-(right j).1) := by
  simp only [right,left,Prod.mk.injEq]
  constructor <;> ring

theorem left_bounds (j : ℕ) : 0 ≤ (left j).2 ∧
    rho * (left j).2 < (left j).1 ∧ 2*(left j).2 < (left j).1 := by
  induction j with
  | zero => norm_num [left]
  | succ j ih =>
    obtain ⟨hy,he,hx⟩ := ih
    simp only [left]
    refine ⟨by omega,?_,by omega⟩
    have u := mul_lt_mul_of_pos_left he (sub_pos.mpr rho_bounds.2)
    have v := congrArg (fun y => y*((left j).2:ℝ)) rho_eq
    push_cast
    linarith

def Comb (F : ℕ → ℤ × ℤ) (a b : ℤ) : Prop :=
  ∃ j k l : ℕ,
    a = k*(F j).1 + l*(F (j+1)).1 ∧ b = k*(F j).2 + l*(F (j+1)).2

theorem left_cover (a b : ℤ) (ha : 0<a) (hb : 0≤b)
    (h : rho*b < a) : Comb left a b := by
  by_cases e : 3*b ≤ a
  · exact ⟨0,(a-3*b).toNat,b.toNat,by simp [left]; omega,by simp [left]; omega⟩
  have t : b < a := by
    have hp := mul_le_mul_of_nonneg_right rho_bounds.1
      (show 0 ≤ (b:ℝ) by exact_mod_cast hb)
    have : (b:ℝ)<a := by linarith [show 0 ≤ (b:ℝ) by exact_mod_cast hb]
    exact_mod_cast this
  have ht : rho*((3*b-a:ℤ):ℝ) < b := by
    have u := mul_lt_mul_of_pos_left h rho_pos
    have v := congrArg (fun y => y*(b:ℝ)) rho_eq
    push_cast
    linarith
  obtain ⟨j,k,l,hk,hl⟩ := left_cover b (3*b-a) (by omega) (by omega) ht
  refine ⟨j+1,k,l,?_,?_⟩
  · rw [left_succ (j+1),left_succ j]
    rw [left_succ j] at hk hl
    simp only at hk hl ⊢
    linear_combination 3*hk-hl
  · simpa only [left] using hk
termination_by a.toNat
decreasing_by omega

theorem right_cover (a b : ℤ) (ha : 0<a) (hb : a≤b)
    (h : (b:ℝ) < rho*a) : Comb right a b := by
  by_cases e : b ≤ 2*a
  · exact ⟨0,(2*a-b).toNat,(b-a).toNat,
      by norm_num [right,left]; omega,by norm_num [right,left]; omega⟩
  have t : b < 3*a := by
    have u := mul_lt_mul_of_pos_right rho_bounds.2 (show (0:ℝ)<a by exact_mod_cast ha)
    exact_mod_cast (h.trans u)
  have ht : (a:ℝ) < rho*((3*a-b:ℤ):ℝ) := by
    have u := mul_lt_mul_of_pos_left h rho_pos
    have v := congrArg (fun y => y*(a:ℝ)) rho_eq
    push_cast
    linarith
  obtain ⟨j,k,l,hk,hl⟩ := right_cover (3*a-b) a (by omega) (by omega) ht
  refine ⟨j+1,k,l,?_,?_⟩
  · simpa only [right_succ] using hl
  · rw [right_succ (j+1),right_succ j]
    rw [right_succ j] at hk hl
    simp only at hk hl ⊢
    linear_combination 3*hl-hk
termination_by a.toNat
decreasing_by omega

#print axioms left_cover
#print axioms right_cover
end Part
end ThreeCubesResearch.ICN

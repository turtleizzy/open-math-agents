import Dec28XSTriFar
import Dec28XSTriShort
import Dec28XSTriUniform

/-! For every admissible class, a balanced ternary row with fixed surplus
r+1 can start at depth floor(5r/3)+O_n(1). -/
namespace ThreeCubesResearch.XS.Tri

theorem PairPoint.curve {n t x y : ℤ} {m : ℕ} (g : PairPoint 2 t n (2*m) x y)
    (hm : 0 < m) :
    ∃ f : Curve, f.Q=3^(2*m) ∧ f.l=2*t^2 ∧ n=2*f.x^3+f.y^3+3*f.Q^3*f.v ∧
      |f.x|≤allowance 2 t*f.Q^2 ∧ |f.y|≤allowance 2 t*f.Q^2 := by
  obtain ⟨p,u,d⟩ := g.derivative
  obtain ⟨v,hv⟩ := g.accurate
  have q : (3:ℤ)^(2*m)=3*3^(2*m-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤2*m)]
  refine ⟨⟨x,y,2*t^2,p,-v,3^(2*m),3^(2*m-1),g.ux,u,q,d⟩,rfl,rfl,?_,?_,?_⟩
  · dsimp
    rw [pow_succ' _ (3*(2*m)),Nat.mul_comm 3 (2*m),pow_mul] at hv
    linear_combination -hv
  · dsimp
    rw [←pow_mul,Nat.mul_comm (2*m) 2]
    exact g.sx
  · dsimp
    rw [←pow_mul,Nat.mul_comm (2*m) 2]
    exact g.sy

theorem short_twin {n t x y : ℤ} {m c : ℕ} (g : PairPoint 2 t n (2*m) x y)
    (large : c+1 ≤ m) (slack : 8*(allowance 2 t+4+4*|2*t^2|)<3^c) :
    Strong n (5*m+2*c+1) (3*m+1) := by
  obtain ⟨f,q,l,eq,b,d⟩ := g.curve (by omega)
  rw [show 5*m+2*c+1=3*m+(2*(m+c)+1) by omega]
  refine f.shifted_tail (by omega) ?_ ?_ ?_ eq b d (by have := allowance_pos 2 t; omega) ?_
  · rw [q,←pow_mul]
    exact pow_dvd_pow _ (by omega)
  · rw [q,←pow_add]
    exact pow_dvd_pow _ (by omega)
  · rw [q,←pow_mul]
    congr 1
    omega
  · rw [q,l,←pow_mul,←pow_add _ (3*m),
      show 3*m+2*(m+c)=c+(2*m*2)+(m+c) by omega,pow_add _ _ (m+c),pow_add _ c]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right slack (by positivity)) (by positivity)

def Rate (n : ℤ) : Prop := ∃ C : ℕ, ∀ r : ℕ, Strong n (5*r/3+C) (r+1)

theorem Rate.neg {n : ℤ} (h : Rate n) : Rate (-n) := by
  obtain ⟨C,g⟩ := h
  exact ⟨C,fun r => (g r).neg⟩

theorem triple_rate {n : ℤ} (h : 9∣n-3) : Rate n := by
  obtain ⟨t,e,s⟩ := get_seed (n:=n) (a:=2) (r:=1)
    (by omega) (by decide) (by decide) (by norm_num; omega)
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (8*(allowance 2 t+4+4*|2*t^2|))
    (by decide : (1:ℤ)<3)
  refine ⟨7*c+5*e+16,?_⟩
  intro r
  let m := r/3+c+e+3
  obtain ⟨x,y,p⟩ := s.solve (D:=2*m) (N:=n) (by unfold m; omega)
    (by rw [sub_self]; exact dvd_zero _)
  have u := short_twin p (by unfold m; omega : c+1 ≤ m) hc
  exact u.weaken (by unfold m; omega) (by unfold m; omega)

theorem rate (n : ℤ) : Admissible n ↔ Rate n := by
  constructor
  · intro h
    unfold Admissible Int.ModEq at h
    by_cases p : 9∣n-3
    · exact triple_rate p
    by_cases q : 9∣-n-3
    · simpa using (triple_rate q).neg
    obtain ⟨C,c⟩ := near_start (n:=n) (by omega)
    exact ⟨C,fun r => (c r).weaken (by omega) le_rfl⟩
  · rintro ⟨C,c⟩
    obtain ⟨x,y,z,g⟩ := c 1
    exact admissible_of_level ((pow_dvd_pow (3:ℤ) (by omega : 2≤C+2+(1+1))).trans
      (g (C+2) (by omega)))

#print axioms short_twin
#print axioms triple_rate
#print axioms rate
end ThreeCubesResearch.XS.Tri

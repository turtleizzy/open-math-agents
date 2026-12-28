import Dec28XSTriSize
import Dec28XSTriScalar

/-! The short binary lift brings the starting depth to the requested
surplus plus a constant at five of the seven admissible classes. -/
namespace ThreeCubesResearch.XS.Tri

def Ternary.neg (x : Ternary) : Ternary where
  val j := -x.val j
  step j := -x.step j
  short j := by rw [abs_neg]; exact x.short _
  centered j := by rw [abs_neg]; exact x.centered _
  next j := by rw [x.next]; ring

theorem Strong.neg {n : ℤ} {J R : ℕ} (h : Strong n J R) : Strong (-n) J R := by
  obtain ⟨x,y,z,g⟩ := h
  refine ⟨x.neg,y.neg,z.neg,?_⟩
  intro j hj
  obtain ⟨u,hu⟩ := g j hj
  exact ⟨-u,by simp only [Ternary.neg]; linear_combination -hu⟩

theorem binary_start {n t : ℤ} {e : ℕ} (s : Seed 1 n t e) :
    ∃ C : ℕ, ∀ k≥e+2, Strong n (2*k+C) (2*k+1) := by
  obtain ⟨C,hC⟩ := pow_unbounded_of_one_lt (2*allowance 1 t) (by decide : (1:ℤ)<3)
  refine ⟨2+C,?_⟩
  intro k hk
  let N := n-(3:ℤ)^(3*k)
  have thick : (3:ℤ)^(e+2)∣N-n := by
    unfold N
    rw [sub_right_comm,sub_self,zero_sub,dvd_neg]
    exact pow_dvd_pow _ (by omega)
  obtain ⟨x,y,p⟩ := s.solve (D:=k+1) (by omega) thick
  have bound {a : ℤ} (h : |a|≤allowance 1 t*3^(2*(k+1))) : 2*|a|<3^(2*k+(2+C)) := by
    rw [show 2*k+(2+C)=C+2*(k+1) by omega,pow_add]
    exact (mul_le_mul_of_nonneg_left h (by decide : (0:ℤ)≤2)).trans_lt (by
      rw [←mul_assoc]
      exact mul_lt_mul_of_pos_right hC (by positivity))
  obtain ⟨v,hv⟩ := (pow_dvd_pow (3:ℤ) (by omega : 3*k+2≤3*(k+1)+1)).trans p.accurate
  rw [one_mul,pow_add] at hv
  unfold N at hv
  refine scaled_tail (bound p.sx) (bound p.sy) (by omega : k<2*k+(2+C))
    (v:=1-9*v) (by omega) ?_
  linear_combination -hv

def NearStart (n : ℤ) : Prop := ∃ C : ℕ, ∀ r : ℕ, Strong n (r+C) (r+1)

theorem NearStart.neg {n : ℤ} (h : NearStart n) : NearStart (-n) := by
  obtain ⟨C,g⟩ := h
  exact ⟨C,fun r => (g r).neg⟩

theorem unit_start {n c : ℤ} (hc : c=1 ∨ c= -1) (root : 9∣n-c) : NearStart n := by
  refine ⟨10,?_⟩
  intro r
  exact (double_unit hc root (k:=r/10+1) (by omega)).weaken (by omega) (by omega)

theorem pair_start {n b : ℤ} (hn : n≠0) (u : ¬3∣b) (root : 9∣b^3+1-n) : NearStart n := by
  obtain ⟨t,e,s⟩ := get_seed (a:=1) hn (by decide) u (by simpa using root)
  obtain ⟨C,hC⟩ := binary_start s
  refine ⟨C+2*e+6,?_⟩
  intro r
  exact (hC (r/2+e+3) (by omega)).weaken (by omega) (by omega)

theorem near_start {n : ℤ}
    (h : 9∣n ∨ 9∣n-1 ∨ 9∣n+1 ∨ 9∣n-2 ∨ 9∣n+2) : NearStart n := by
  by_cases hn : n=0
  · subst n
    let z := digits 0
    have e (j : ℕ) : z.val j=0 := z.is_int (by simp) (by simp [z,digits_limit])
    exact ⟨0,fun _ => ⟨z,z,z,fun j _ => by simp [e]⟩⟩
  rcases h with h|h|h|h|h
  · exact pair_start hn (b:= -1) (by decide) (by norm_num; omega)
  · exact unit_start (Or.inl rfl) h
  · exact unit_start (Or.inr rfl) (by omega : 9∣n-(-1))
  · exact pair_start hn (b:=1) (by decide) (by norm_num; omega)
  · have a := pair_start (neg_ne_zero.mpr hn) (b:=1) (by decide) (by norm_num; omega)
    simpa using a.neg

#print axioms binary_start
#print axioms near_start
end ThreeCubesResearch.XS.Tri

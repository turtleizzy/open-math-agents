import Dec30NXSixReduce

/-! Choosing a minimum norm element in the congruence lattice. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Six

def L (m r x y : ℤ) := m∣x-r*y

variable {m r x y z w : ℤ}

theorem L.norm (p : L m r x y) (i : m∣r^2-6) : m∣N x y := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := i
  exact ⟨a*(x+r*y)+c*y^2,by unfold N;linear_combination (x+r*y)*b+y^2*d⟩

theorem L.reduce (p : L m r x y) (q : L m r z w) (i : m∣r^2-6) (a b : ℤ) :
    L m r (z-a*x-6*b*y) (w-a*y-b*x) := by
  obtain ⟨h,n⟩ := p
  obtain ⟨j,k⟩ := q
  obtain ⟨s,t⟩ := i
  exact ⟨j+(r*b-a)*h+b*y*s,by linear_combination k+(r*b-a)*n+b*y*t⟩

structure Minimal (m r x y : ℤ) : Prop where
  mem : L m r x y
  nz : N x y≠0
  least : ∀ z w : ℤ, L m r z w → N z w≠0 → |N x y|≤|N z w|

theorem exists_min (hm : m≠0) (r : ℤ) : ∃ x y : ℤ, Minimal m r x y := by
  classical
  let P (n : ℕ) := ∃ x y : ℤ, L m r x y ∧ N x y≠0 ∧ (N x y).natAbs=n
  have h : ∃ n, P n := by
    exact ⟨_,m,0,by simp [L],by simp [N,hm],rfl⟩
  obtain ⟨x,y,i,j,k⟩ := Nat.find_spec h
  refine ⟨x,y,i,j,?_⟩
  intro z w t u
  have l := Nat.find_min' h (show P (N z w).natAbs from ⟨z,w,t,u,rfl⟩)
  rw [←k] at l
  simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr l)

theorem Minimal.divide (h : Minimal m r x y) (i : m∣r^2-6) (p : L m r z w) :
    ∃ a b : ℤ, z=a*x+6*b*y ∧ w=a*y+b*x := by
  obtain ⟨u,v,⟨a,e⟩,⟨b,f⟩,k⟩ := remainder (z*x-6*w*y) (w*x-z*y) h.nz
  let P := z-a*x-6*b*y
  let Q := w-a*y-b*x
  have j : N u v=N P Q*N x y := by
    have e' : u=P*x-6*Q*y := by unfold P Q;unfold N at e;linear_combination -e
    have f' : v=Q*x-P*y := by unfold P Q;unfold N at f;linear_combination -f
    rw [e',f']
    unfold N
    ring
  have n : N P Q=0 := by
    by_contra l
    have t := h.least P Q (h.mem.reduce p i a b) l
    rw [j,abs_mul,← sq_abs,sq] at k
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right t (abs_nonneg _))) k
  obtain ⟨s,t⟩ := nontrivial n
  unfold P at s
  unfold Q at t
  exact ⟨a,b,by omega,by omega⟩

theorem Minimal.det (h : Minimal m r x y) (i : m∣r^2-6) :
    N x y ∣ m ∧ IsCoprime x y := by
  obtain ⟨a,b,k,l⟩ := h.divide i (show L m r m 0 by simp [L])
  obtain ⟨c,d,p,q⟩ := h.divide i (show L m r r 1 by simp [L])
  refine ⟨⟨a*d-b*c,?_⟩,d,c,by linear_combination -q⟩
  unfold N
  linear_combination k-(c*x+6*d*y)*l+(a*x+6*b*y)*q

#print axioms exists_min
#print axioms Minimal.det
end Toric.Six

end ThreeCubesResearch.NX

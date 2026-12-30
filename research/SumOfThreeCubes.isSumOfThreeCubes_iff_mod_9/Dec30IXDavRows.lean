import Dec30IXDavGrowth
import Dec30IXDavLift

/-! The two-ninths displacement and simultaneous precision at three. -/
namespace ThreeCubesResearch.IX.Davenport

set_option maxHeartbeats 1000000

/-- The pair sum can be signed. The error and the integer displacement
have separate estimates. -/
structure Near (n C L : ℤ) (k : ℕ) (c x h j : ℤ) : Prop where
  sum_large : L < |c|
  height : L < h
  shift_large : L < |j|
  nonzero : 0 < |j|
  gap : 4*|j| < h
  row : 3*c*(h^2-4*j) = 4*(n-x^3)-c^3
  parity : (h^2-4*j) % 4 = c^2 % 4
  output : ∃ y z : ℤ, y+z=c ∧ y-z=h ∧ x^3+y^3+z^3 = n+3*c*j
  bound : |j|^9 ≤ C^9*h^2
  error : |3*c*j|^9 ≤ (15*C)^9*h^4
  precision : ¬9 ∣ n → (3:ℤ)^(k+1) ∣ j

variable {n C L c x h j m : ℤ} {k : ℕ}

theorem Near.flip (e : Near n C L k c x h j) :
    Near (-n) C L k (-c) (-x) h j := by
  obtain ⟨y,z,s,t,r⟩ := e.output
  refine ⟨by simpa using e.sum_large,e.height,e.shift_large,e.nonzero,e.gap,
    ?_,by simpa using e.parity,⟨-z,-y,by omega,by omega,?_⟩,e.bound,?_,?_⟩
  · linear_combination -e.row
  · linear_combination -r
  · rw [show 3*(-c)*j = -(3*c*j) by ring, abs_neg]
    exact e.error
  · intro hn
    exact e.precision (by omega)

theorem chosen (m L : ℤ) (k : ℕ) (hm : m % 3 ≠ 2) :
    ∃ c x h j : ℤ, Near (6*m) (cost m) L k c x h j := by
  let M := max (max (3*|m|) (14 + cost m)) L
  obtain ⟨r, eq, cond⟩ : ∃ r : ℤ, (1+3*r)%2 = m%2 ∧
      (¬9 ∣ 6*m → m = 1 + 3*r) := by
    by_cases d : 9 ∣ 6*m
    · exact ⟨m-1, by omega, by omega⟩
    · have d0 : m % 3 ≠ 0 := by
        intro h
        apply d
        exact ⟨2*(m/3), by omega⟩
      exact ⟨m/3, by omega, by omega⟩
  obtain ⟨b,t,big,eb,ep,dv⟩ := arbitrarily_large r k M
  obtain ⟨u,X,H,J,dat⟩ := build m b (by omega) (by omega)
  have b1 : 3*|m| ≤ b := by unfold M at big; omega
  have b2 : 14 + cost m ≤ b := by unfold M at big; omega
  have b3 : L < b := by unfold M at big; omega
  have b4 : 1 ≤ b := by have := cost_pos m; omega
  obtain ⟨up,bh,bj,hj,small,err⟩ := dat.estimates b1 b2
  obtain ⟨y,z,s,f,g,p⟩ := dat.output
  refine ⟨u,X,H,J,?_,by omega,by omega,by omega,hj,dat.row,p,⟨y,z,s,f,g⟩,small,err,?_⟩
  · have le := (dat.size b1 b2).1
    have a : b ≤ b^6 := le_self_pow₀ b4 (by decide)
    have := le_abs_self u
    omega
  · intro dn
    exact three_precision dv (dat.shift.trans (reduced m b r t (cond dn) eb))

/-- For every level divisible by six the displacement is of order at most
the two-ninths power of the difference. At levels with valuation one at
three it can also be made divisible by an arbitrary power of three. -/
theorem rows (hn : 6 ∣ n) :
    ∃ C : ℤ, 0 < C ∧ ∀ (L : ℤ) (k : ℕ),
      ∃ c x h j : ℤ, Near n C L k c x h j := by
  obtain ⟨m,rfl⟩ := hn
  by_cases hm : m % 3 = 2
  · refine ⟨cost (-m),cost_pos _,fun L k => ?_⟩
    obtain ⟨c,x,h,j,r⟩ := chosen (-m) L k (by omega)
    exact ⟨-c,-x,h,j, by simpa using r.flip⟩
  · exact ⟨cost m,cost_pos m,fun L k => chosen m L k hm⟩

#print axioms Near.flip
#print axioms chosen
#print axioms rows

end ThreeCubesResearch.IX.Davenport

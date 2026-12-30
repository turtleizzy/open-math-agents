import Dec30NXStepOrder

/-! An odd root separates the two powers used by the finite-field estimate. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

variable {F : Type*} [Field F] {p a k : ℕ} [CharP F p] {f g h : F[X]}

theorem odd_block {m u v w z : ℕ} (b : 2*k+1=p) (m₁ : Odd m)
    (q : 2*a+m<p) (i : v<a) (j : z<a) (e : p*u+v=p*w+z+k*m) : False := by
  have t : 2*v+m+p*(2*u) = 2*z+p*(2*w+m) := by
    nlinarith only [e,congrArg (fun x => x*m) b]
  have u' := congrArg (fun l : ℕ => l%p) t
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : 2*v+m<p),Nat.mod_eq_of_lt (by omega : 2*z<p)] at u'
  obtain ⟨r,e'⟩ := m₁
  omega

theorem order_bound (t : F) (f : F[X]) : rootMultiplicity t f ≤ f.natDegree := by
  classical
  rw [←Polynomial.count_roots]
  exact (Multiset.count_le_card _ _).trans f.card_roots'

theorem distinct (b : 2*k+1=p) (d : 2*a+f.natDegree<p) (t : F) (q : Odd (rootMultiplicity t f))
    (i : derivative^[a] g=0) (j : derivative^[a] h=0) (v : g≠0 ∨ h≠0) :
    g-h*f^k≠0 := by
  have nf : f≠0 := by rintro rfl; simp at q
  intro e
  have r := sub_eq_zero.mp e
  have nh : h≠0 := by
    intro m
    rw [m,zero_mul] at r
    exact v.elim (fun y => y r) (fun y => y m)
  have ng : g≠0 := by rw [r];exact mul_ne_zero nh (pow_ne_zero _ nf)
  obtain ⟨u,v,l,v'⟩ := sparse ng i t p
  obtain ⟨w,z,m,z'⟩ := sparse nh j t p
  apply odd_block b q (by have := order_bound t f; omega) v' z' (u:=u) (w:=w)
  rw [←l,←m,r,times_power nf nh]

#print axioms distinct

end Step

end ThreeCubesResearch.NX

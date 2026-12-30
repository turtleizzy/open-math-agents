import Dec30NXTEscape

/-! Track the class of the positive coordinate quotient modulo rational cubes. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {n u v a c A C H G : ℤ} {z : ℚ}

def Assigned (a c : ℤ) (z : ℚ) : Prop := ∃ x : ℚ, (a:ℚ)=(c:ℚ)*z*x^3

def Carries (n u v h : ℤ) (z : ℚ) : Prop :=
  ∃ a b c d, Mixed n a b c d ∧ a*d<0 ∧ v*d=u*c ∧ |c|=h ∧ Assigned a c z

def Free (bad : Finset ℚ) (a c : ℤ) : Prop := ∀ z ∈ bad, ¬ Assigned a c z

theorem Assigned.share (p : Assigned a c z) (q : Assigned A C z) (hn : A≠0) :
    Trivial (a*C) (A*c) := by
  obtain ⟨x,hx⟩ := p
  obtain ⟨y,hy⟩ := q
  have yn : y≠0 := by
    intro e
    rw [e] at hy
    simp at hy
    exact hn hy
  refine ⟨x/y,?_⟩
  push_cast
  rw [hx,hy]
  field_simp

theorem separated (hn : n≠0) (hu : u<0) (hv : 0<v) (lt : H<G)
    (p : Carries n u v H z) (q : Carries n u v G z) :
    H^5 ≤ v^9*n^6*G := by
  obtain ⟨a,b,c,d,r,i,j,rfl,k⟩ := p
  obtain ⟨A,B,C,D,s,e,f,rfl,g⟩ := q
  have ne : C≠c := by intro h;subst C;exact lt_irrefl _ lt
  have gap := quintic_gap r s hn hu hv j f i e ne lt.le
    (k.share g (s.row.nz s.dn).1)
  have un : 0< -u := by omega
  have u1 : 1≤729*(-u)^3 := by
    have : 0<729*(-u)^3 := by positivity
    omega
  exact (le_mul_of_one_le_left (by positivity) u1).trans gap

#print axioms Assigned.share
#print axioms separated
end Toric

end ThreeCubesResearch.NX

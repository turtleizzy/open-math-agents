import Dec30QCSplGap

/-! Three scalar divisibilities on a proportional pair force a linear integral quotient. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

variable {s t p w : ℤ}

def Cross (s t a b c d : ℤ) : Prop :=
  ∃ u v, a*c=s*u ∧ a*d=s*v ∧ b*c=t*u ∧ b*d=t*v

def Test (s a c : ℤ) : Prop := s ≠ 0 → s ∣ a*c

theorem cross_left (hs : s ≠ 0) (e : a*t=b*s) (h : Test s a c)
    (j : Test t b d) (k : Test (s+t) (a+b) (c+d)) : Cross s t a b c d := by
  obtain ⟨u,f⟩ := h hs
  have p : b*c=t*u := by
    apply mul_left_cancel₀ hs
    linear_combination t*f-c*e
  by_cases ht : t=0
  · subst t
    have hb : b=0 := (mul_eq_zero.mp (by simpa using e.symm :
      b*s=0)).resolve_right hs
    subst b
    simp only [add_zero] at k
    obtain ⟨v,g⟩ := k hs
    exact ⟨u,v-u,f,by linear_combination g-f,p,by ring⟩
  obtain ⟨v,g⟩ := j ht
  refine ⟨u,v,f,?_,p,g⟩
  apply mul_left_cancel₀ ht
  linear_combination s*g+d*e

theorem cross (nz : s ≠ 0 ∨ t ≠ 0) (e : a*t=b*s) (h : Test s a c)
    (j : Test t b d) (k : Test (s+t) (a+b) (c+d)) : Cross s t a b c d := by
  rcases nz with hs|ht
  · exact cross_left hs e h j k
  have l : Test (t+s) (b+a) (d+c) := by
    rw [add_comm t,add_comm b,add_comm d]
    exact k
  obtain ⟨v,u,r,f,q,g⟩ := cross_left ht e.symm j h l
  exact ⟨u,v,g,q,f,r⟩

theorem Cross.all (h : Cross s t a b c d) (p w : ℤ) :
    s*p+t*w ∣ (a*p+b*w)*(c*p+d*w) := by
  obtain ⟨u,v,e,f,g,k⟩ := h
  exact ⟨u*p+v*w,by linear_combination p^2*e+p*w*f+p*w*g+w^2*k⟩

#print axioms cross
#print axioms Cross.all

end Spl

end ThreeCubesResearch.QC

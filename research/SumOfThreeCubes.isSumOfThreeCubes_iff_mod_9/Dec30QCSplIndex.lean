import Dec30QCSplPanel
import Dec30QCSplRate

/-! The squared reduced denominator divides the determinant in the projected coordinates. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

variable {s t i j m n : ℤ}

theorem Rate.square (h : Rate s t a b c d i j m n)
    (e : a+c+3*u=2*s) (f : b+d+3*v=2*t) : j^2 ∣ u*t-v*s := by
  obtain ⟨x,hx⟩ := h.left
  obtain ⟨y,hy⟩ := h.right
  have p : j ∣ u*n-v*m := by
    apply h.cop.symm.dvd_of_dvd_mul_left
    refine ⟨u*(2*n-y)-v*(2*m-x),?_⟩
    rw [h.one,h.first,hx] at e
    rw [h.two,h.second,hy] at f
    linear_combination u*f-v*e
  obtain ⟨z,g⟩ := p
  rw [h.first,h.second]
  exact ⟨z,by linear_combination j*g⟩

namespace Row

variable {P Q : Row}

def slopes (P Q : Row) (l : ℤ) : Prop :=
  l=2 ∧ ∃ i j m n, j^2 ∣ P.S*Q.x-Q.S*P.x ∧
    (Rate P.T Q.T P.A Q.A P.B Q.B i j m n ∨
      Rate P.T Q.T P.B Q.B P.A Q.A i j m n)

theorem Full.slopes_of (h : Full P Q l) (hn : nz P Q) : slopes P Q l := by
  obtain ⟨k,f,g,r⟩ := h.four
  obtain ⟨u,e⟩ := proportional hn k
  subst l
  have a : (P.cut Q 2).S ≠ 0 := by rw [cut_sum]; exact hn
  have b : (P.cut Q 2).T=0 := cut_zero P Q 2
  have p := test a b f
  have q := test a b g
  have w := test a b r
  rw [show (lin P Q 1 1).T=P.T+Q.T by simp [T,S,lin]; ring,
    show (lin P Q 1 1).A=P.A+Q.A by simp [A,lin]; ring,
    show (lin P Q 1 1).B=P.B+Q.B by simp [B,lin]; ring] at w
  have d : P.S*Q.x-Q.S*P.x=P.S*Q.T-Q.S*P.T := by unfold T; ring
  refine ⟨rfl,?_⟩
  rcases e with e|e
  · obtain ⟨i,j,m,n,t⟩ := rate (nondeg hn) e (cross (nondeg hn) e p q w)
    refine ⟨i,j,m,n,?_,Or.inl t⟩
    rw [d]
    apply t.square <;> unfold A B T S <;> ring
  have w' : Cross P.T Q.T P.B Q.B P.A Q.A := by
    apply cross (nondeg hn) e
    · intro v; rw [mul_comm]; exact p v
    · intro v; rw [mul_comm]; exact q v
    · intro v; rw [mul_comm]; exact w v
  obtain ⟨i,j,m,n,t⟩ := rate (nondeg hn) e w'
  refine ⟨i,j,m,n,?_,Or.inr t⟩
  rw [d]
  apply t.square <;> unfold A B T S <;> ring

theorem slopes_iff (hn : nz P Q) : Full P Q l ↔ slopes P Q l := by
  refine ⟨fun h => h.slopes_of hn,?_⟩
  rintro ⟨u,i,j,m,n,_,f⟩
  exact Coeff.full ⟨u,f.imp Rate.cross Rate.cross⟩

#print axioms Rate.square
#print axioms slopes_iff

end Row
end Spl

end ThreeCubesResearch.QC

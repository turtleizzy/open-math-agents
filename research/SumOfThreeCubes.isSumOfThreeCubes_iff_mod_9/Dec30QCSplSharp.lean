import Dec30QCSplIndex

/-! A canonical basis at each reduced rational slope attains the determinant bound. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

namespace Row

variable {P Q V W : Row}

variable {i j m n h : ℤ}

def point (i j m s : ℤ) : Row :=
  ⟨j*m-2*s,(i-j)*m+2*s,(j-i)*m-s⟩

theorem pointS (i j m s : ℤ) : (point i j m s).S=s := by simp [point,S]; ring
theorem pointT (i j m s : ℤ) : (point i j m s).T=j*m := by rw [T,pointS]; simp [point]
theorem pointA (i j m s : ℤ) : (point i j m s).A=i*m := by simp [point,A]; ring
theorem pointB (i j m s : ℤ) : (point i j m s).B=(2*j-i)*m-3*s := by simp [point,B]; ring

def first (i j h : ℤ) := point i j h 1
def second (i j : ℤ) := point i j j 0

theorem basis (i j h s r : ℤ) :
    lin (first i j h) (second i j) s r=point i j (h*s+j*r) s := by
  simp only [lin,first,second,point]
  congr 1 <;> ring

theorem determinant (i j h : ℤ) :
    (first i j h).S*(second i j).x-(second i j).S*(first i j h).x=j^2 := by
  rw [first,second,pointS,pointS]
  simp [point]
  ring

theorem inverse (e : IsCoprime i j) : ∃ h, j ∣ i*h+3 := by
  obtain ⟨a,b,g⟩ := e
  exact ⟨-3*a,3*b,by linear_combination -3*g⟩

theorem sharp (p : j ≠ 0) (e : IsCoprime i j) (z : j ∣ i*h+3) :
    let P := first i j h
    let Q := second i j
    nz P Q ∧ Full P Q 2 ∧ Rate P.T Q.T P.A Q.A P.B Q.B i j h j := by
  have d := determinant i j h
  have hn : nz (first i j h) (second i j) := by unfold nz; rw [d]; exact pow_ne_zero _ p
  have f : Rate (first i j h).T (second i j).T (first i j h).A (second i j).A
      (first i j h).B (second i j).B i j h j := by
    rw [first,second,pointT,pointT,pointA,pointA,pointB,pointB]
    obtain ⟨u,g⟩ := z
    exact ⟨p,e,rfl,rfl,rfl,rfl,⟨2*h-u,by linear_combination -g⟩,
      ⟨2*j-i,by ring⟩⟩
  exact ⟨hn,Coeff.full ⟨rfl,Or.inl f.cross⟩,f⟩

theorem contains (e : IsCoprime i j) (z : j ∣ i*h+3)
    {s : ℤ} (u : P.T=j*m) (a : P.A=i*m) (v : P.S=s) (d : j ∣ P.B) :
    ∃ r, lin (first i j h) (second i j) s r=P := by
  have f : P.B=(2*j-i)*m-3*s := by
    unfold T S at u
    unfold A at a
    unfold S at v
    unfold B
    linear_combination 2*u-a-3*v
  obtain ⟨w,g⟩ := z
  obtain ⟨b,r⟩ := d
  have l : j ∣ m-h*s := by
    apply e.symm.dvd_of_dvd_mul_left
    exact ⟨2*m-b-w*s,by linear_combination f-r-s*g⟩
  obtain ⟨y,t⟩ := l
  refine ⟨y,?_⟩
  rw [basis,show h*s+j*y=m by omega]
  cases P with
  | mk x y z =>
    simp only [point,T,A,S,sub_mul] at u a v ⊢
    congr 1 <;> omega

#print axioms determinant
#print axioms sharp
#print axioms contains

end Row
end Spl

end ThreeCubesResearch.QC

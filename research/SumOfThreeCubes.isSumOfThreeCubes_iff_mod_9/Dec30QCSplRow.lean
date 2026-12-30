import Dec30QCSplCross

/-! One distinguished vector determines the shift and the slope of a full rank chart. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

structure Row where
  x : ℤ
  y : ℤ
  z : ℤ

namespace Row

variable {P Q V W : Row}

def lin (P Q : Row) (u v : ℤ) :=
  Row.mk (u*P.x+v*Q.x) (u*P.y+v*Q.y) (u*P.z+v*Q.z)

def S (P : Row) := P.y+P.z
def T (P : Row) := P.x+2*P.S
def A (P : Row) := P.x+P.y
def B (P : Row) := P.x+P.z

def ok (P : Row) (l : ℤ) := Pair l P.x P.y P.z

def cut (P Q : Row) (l : ℤ) :=
  lin P Q (Q.x+l*Q.S) (-(P.x+l*P.S))

def nz (P Q : Row) := P.S*Q.x-Q.S*P.x ≠ 0

theorem cut_sum (P Q : Row) (l : ℤ) : (P.cut Q l).S=P.S*Q.x-Q.S*P.x := by
  unfold cut lin S
  dsimp only
  ring

theorem cut_zero (P Q : Row) (l : ℤ) : (P.cut Q l).x+l*(P.cut Q l).S=0 := by
  rw [cut_sum]
  simp only [cut,lin]
  ring

theorem proportional (h : nz P Q) (w : (P.cut Q l).ok l) :
    l=2 ∧ (P.A*Q.T=Q.A*P.T ∨ P.B*Q.T=Q.B*P.T) := by
  have hs : (P.cut Q l).S ≠ 0 := by rw [cut_sum]; exact h
  obtain ⟨e,g⟩ := kernel w hs (cut_zero P Q l)
  subst l
  refine ⟨rfl,?_⟩
  simp only [cut,lin] at g
  unfold A B T
  rcases g with g|g
  · exact Or.inl (by linear_combination g)
  · exact Or.inr (by linear_combination g)

theorem ok_two (P : Row) : P.ok 2 ↔ P.S=0 ∨ P.T ∣ P.A*P.B := by
  unfold ok S T A B Pair
  constructor
  · rintro ⟨u,e⟩
    have h := Sft.shifted_eq P.x P.y P.z u
    change Piv.form 1 (P.x+3*(P.y+P.z)) u _=_ at e
    rw [e,sub_self,eq_comm,mul_eq_zero,mul_eq_zero] at h
    rcases h with (v|v)|v
    · contradiction
    · exact Or.inl v
    · exact Or.inr ⟨_,(sub_eq_zero.mp v).symm⟩
  rintro (h|⟨u,h⟩)
  · refine ⟨0,?_⟩
    change Piv.form 1 (P.x+3*(P.y+P.z)) 0 _=_
    exact (sub_eq_zero.mp (by rw [Sft.shifted_eq,h,mul_zero,zero_mul])).symm
  refine ⟨u+P.x+(P.y+P.z),?_⟩
  change Piv.form 1 (P.x+3*(P.y+P.z)) _ _=_
  unfold S at h
  linear_combination -Sft.shifted_eq P.x P.y P.z (u+P.x+(P.y+P.z))+3*(P.y+P.z)*h

def probe (V W : Row) : Row :=
  if V.S=0 then lin V W 1 V.T else V

theorem test (h : W.S ≠ 0) (g : W.T=0) (e : (V.probe W).ok 2) :
    Test V.T V.A V.B := by
  intro hv
  by_cases ha : V.S=0
  · simp only [probe,if_pos ha,ok_two] at e
    have z : (lin V W 1 V.T).S ≠ 0 := by
      rw [show (lin V W 1 V.T).S=V.S+V.T*W.S by simp [S,lin]; ring,ha,zero_add]
      exact mul_ne_zero hv h
    have d := e.resolve_left z
    rw [show (lin V W 1 V.T).T=V.T+V.T*W.T by simp [S,lin,T]; ring,
      g,mul_zero,add_zero,
      show (lin V W 1 V.T).A=V.A+V.T*W.A by simp [A,lin]; ring,
      show (lin V W 1 V.T).B=V.B+V.T*W.B by simp [B,lin]; ring] at d
    obtain ⟨w,f⟩ := d
    exact ⟨w-W.A*V.B-W.B*V.A-V.T*W.A*W.B,by linear_combination f⟩
  rw [probe,if_neg ha,ok_two] at e
  exact e.resolve_left ha

#print axioms proportional
#print axioms ok_two
#print axioms test

end Row
end Spl

end ThreeCubesResearch.QC

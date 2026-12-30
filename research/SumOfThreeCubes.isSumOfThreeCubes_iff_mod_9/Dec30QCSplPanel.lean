import Dec30QCSplRow

/-! Four evaluations and an explicit coefficient criterion for an entire plane of companions. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

namespace Row

variable {P Q V W : Row}

def Full (P Q : Row) (l : ℤ) : Prop := ∀ u v : ℤ, (lin P Q u v).ok l

def Four (P Q : Row) (l : ℤ) : Prop :=
  (cut P Q l).ok l ∧ (P.probe (cut P Q l)).ok l ∧ (Q.probe (cut P Q l)).ok l ∧
    ((lin P Q 1 1).probe (cut P Q l)).ok l

def Coeff (P Q : Row) (l : ℤ) : Prop :=
  l=2 ∧ (Cross P.T Q.T P.A Q.A P.B Q.B ∨ Cross P.T Q.T P.B Q.B P.A Q.A)

theorem Full.probes (h : Full P Q l) (u v : ℤ) :
    ((lin P Q u v).probe (P.cut Q l)).ok l := by
  unfold probe
  split
  · rw [show lin (lin P Q u v) (P.cut Q l) 1 (lin P Q u v).T=
        lin P Q (u+(lin P Q u v).T*(Q.x+l*Q.S)) (v-(lin P Q u v).T*(P.x+l*P.S)) by
      simp only [cut,lin]
      congr 1 <;> ring]
    exact h _ _
  exact h _ _

theorem Full.four (h : Full P Q l) : Four P Q l := by
  refine ⟨h _ _,?_,?_,h.probes 1 1⟩
  · simpa only [lin,one_mul,zero_mul,add_zero] using h.probes 1 0
  · simpa only [lin,one_mul,zero_mul,zero_add] using h.probes 0 1

theorem nondeg (h : nz P Q) : P.T ≠ 0 ∨ Q.T ≠ 0 := by
  by_contra! b
  apply h
  unfold T at b
  linear_combination P.S*b.2-Q.S*b.1

theorem Four.coeff (h : nz P Q) (d : Four P Q l) : Coeff P Q l := by
  obtain ⟨k,f,g,j⟩ := d
  obtain ⟨r,e⟩ := proportional h k
  subst l
  have a : (P.cut Q 2).S ≠ 0 := by rw [cut_sum]; exact h
  have b : (P.cut Q 2).T=0 := cut_zero P Q 2
  have p := test a b f
  have q := test a b g
  have w := test a b j
  rw [show (lin P Q 1 1).T=P.T+Q.T by simp [T,S,lin]; ring,
    show (lin P Q 1 1).A=P.A+Q.A by simp [A,lin]; ring,
    show (lin P Q 1 1).B=P.B+Q.B by simp [B,lin]; ring] at w
  refine ⟨rfl,?_⟩
  rcases e with e|e
  · exact Or.inl (cross (nondeg h) e p q w)
  · right
    apply cross (nondeg h) e
    · intro u; rw [mul_comm]; exact p u
    · intro u; rw [mul_comm]; exact q u
    · intro u; rw [mul_comm]; exact w u

theorem Coeff.full (h : Coeff P Q l) : Full P Q l := by
  obtain ⟨rfl,e⟩ := h
  intro u v
  rw [ok_two]
  right
  rw [show (lin P Q u v).T=P.T*u+Q.T*v by simp [T,S,lin]; ring,
    show (lin P Q u v).A=P.A*u+Q.A*v by simp [A,lin]; ring,
    show (lin P Q u v).B=P.B*u+Q.B*v by simp [B,lin]; ring]
  rcases e with e|e
  · exact e.all u v
  rw [mul_comm (P.A*u+Q.A*v)]
  exact e.all u v

theorem four_iff (h : nz P Q) : Four P Q l ↔ Full P Q l :=
  ⟨fun d => (d.coeff h).full, Full.four⟩

theorem full_iff (h : nz P Q) : Full P Q l ↔ Coeff P Q l :=
  ⟨fun d => d.four.coeff h, Coeff.full⟩

#print axioms four_iff
#print axioms full_iff

end Row
end Spl

end ThreeCubesResearch.QC

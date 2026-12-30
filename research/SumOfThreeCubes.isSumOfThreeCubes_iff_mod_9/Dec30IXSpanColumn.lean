import Dec30IXSpan
import Dec30IXSpanDual

/-! Columns of the multiplication matrix for the quadratic and linear degrees. -/
namespace ThreeCubesResearch.IX.Span

open Matrix

abbrev V := Fin 4 → ℤ

def col (e : L) (a : Q) : V :=
  ![e.x*a.x, e.x*a.y + e.y*a.x, e.x*a.z + e.y*a.y, e.y*a.z]

def four (v w x y : V) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j => ![v,w,x,y] j i

def base (a : Q) (d : L) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a.x, d.x, 0; a.y, d.y, d.x; a.z, 0, d.y]

theorem det_base (a : Q) (d : L) : (base a d).det = res21 a d := by
  simp [base, Matrix.det_fin_three, res21]
  ring

def tailD (d : L) : Matrix (Fin 3) (Fin 1) ℤ := !![0;0;d.x]
def tip (d : L) : Matrix (Fin 1) (Fin 1) ℤ := !![d.y]

abbrev I := Fin 3 ⊕ Fin 1

def extra (a : Q) : Matrix I (Fin 1) ℤ :=
  Matrix.of fun i _ => Sum.elim ![0,a.x,a.y] ![a.z] i

def relation (a : Q) (d : L) : Matrix I (Fin 1) ℤ :=
  Matrix.of fun i _ => Sum.elim ![d.x,-a.x,-a.y] ![-a.z] i

theorem tip_det {d : L} (h : d.y ≠ 0) : (tip d).det ≠ 0 := by
  simpa [tip, Matrix.det_fin_one] using h

theorem kernel (a : Q) (d : L) :
    extend (base a d) (tailD d) (tip d) * relation a d + extra a * tip d = 0 := by
  ext i j
  rcases i with i|i <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, extend,
      base, tailD, tip, relation, extra] <;> ring

def pack (u : Fin 4 → L) (v : Fin 4 → Q) : Matrix I I ℤ :=
  Matrix.of fun i j =>
    let t := (finSumFinEquiv : I ≃ Fin 4) j
    Sum.elim ![(u t).x, (v t).x, (v t).y] ![(v t).z] i

def lead (u : Fin 4 → L) : Matrix (Fin 1) I ℤ :=
  Matrix.of fun _ j => (u ((finSumFinEquiv : I ≃ Fin 4) j)).y

theorem pack_eq (a : Q) (d : L) (u : Fin 4 → L) (v : Fin 4 → Q) :
    extend (base a d) (tailD d) (tip d) * pack u v + extra a * lead u =
    (Matrix.of fun i j => (col (u j) a + col d (v j)) i).submatrix
      (finSumFinEquiv : I ≃ Fin 4) (finSumFinEquiv : I ≃ Fin 4) := by
  have eq0 : (finSumFinEquiv : I ≃ Fin 4) (Sum.inl 0) = 0 := rfl
  have eq1 : (finSumFinEquiv : I ≃ Fin 4) (Sum.inl 1) = 1 := rfl
  have eq2 : (finSumFinEquiv : I ≃ Fin 4) (Sum.inl 2) = 2 := rfl
  have eq3 : (finSumFinEquiv : I ≃ Fin 4) (Sum.inr 0) = 3 := rfl
  ext i j
  rcases i with i|i <;> fin_cases i <;>
    simp [eq0,eq1,eq2,eq3,Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, extend,
      base, tailD, tip, pack, extra, lead, col] <;> ring

#print axioms det_base
#print axioms kernel
#print axioms pack_eq

def InSpan (a : Q) (d : L) (w : V) : Prop :=
  ∃ u v, w = col u a + col d v

theorem lifts {a : Q} {d : L} (hd : d.y ≠ 0)
    {w : Fin 4 → V} (h : ∀ j, InSpan a d (w j)) :
    res21 a d ∣ (Matrix.of fun i j => w j i).det := by
  unfold InSpan at h
  choose u v huv using h
  have eq := factor (base a d) (tailD d) (tip d) (extra a)
    (relation a d) (tip_det hd) (kernel a d) (pack u v) (lead u)
  rw [pack_eq, Matrix.det_submatrix_equiv_self, det_base] at eq
  simp_rw [huv]
  exact ⟨_, eq⟩

#print axioms lifts

end ThreeCubesResearch.IX.Span

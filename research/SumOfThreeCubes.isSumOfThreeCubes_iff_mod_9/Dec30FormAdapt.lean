import Dec30FormPrimitive

/-! A common determinant-one basis for a primitive vector and a primitive linear form. -/
namespace ThreeCubesResearch.Form

open Matrix ICN.Hessian
set_option maxHeartbeats 1400000

theorem dual {X U W J R : V ℤ} (h : (basis3 X U W).det=1) (hj : J ⬝ᵥ R=1) :
    ∃ x y z : ℤ, (J ⬝ᵥ X)*x+(J ⬝ᵥ U)*y+(J ⬝ᵥ W)*z=1 := by
  let m := basis3 X U W
  let r := m.adjugate *ᵥ R
  have hr : m *ᵥ r=R := by rw [show r=m.adjugate *ᵥ R from rfl,
    Matrix.mulVec_mulVec,left_adj h,Matrix.one_mulVec]
  refine ⟨r 0,r 1,r 2,?_⟩
  rw [← hj,← hr]
  simp only [vec3_dotProduct,Matrix.mulVec,basis3,m]
  simp
  ring

theorem det_change (X U W : V ℤ) (a b c d : ℤ) :
    (basis3 X (a • U+b • W) (c • U+d • W)).det=(a*d-b*c)*(basis3 X U W).det := by
  simp [basis3,det_fin_three]
  ring

theorem det_shift (X U W : V ℤ) :
    (basis3 X U (X+W)).det=(basis3 X U W).det := by
  simp [basis3,det_fin_three]
  ring

theorem adapt {X P J R : V ℤ} (hp : P ⬝ᵥ X=1) (hj : J ⬝ᵥ R=1) :
    ∃ U W : V ℤ, (basis3 X U W).det=1 ∧ J ⬝ᵥ U=1 ∧ J ⬝ᵥ W=0 := by
  obtain ⟨U,W,hd⟩ := complete hp
  obtain ⟨x,y,z,he⟩ := dual hd hj
  obtain ⟨k,l,i,j,g,h,ha,hb⟩ := pair (J ⬝ᵥ U) (J ⬝ᵥ W)
  let A := k • U+l • W
  let B := X+(i • U+j • W)
  let t := y*j-z*i
  let n := J ⬝ᵥ X
  have hA : J ⬝ᵥ A=g := by
    simp only [A,dotProduct_add,dotProduct_smul,smul_eq_mul,ha,hb]
    linear_combination g*h
  have hB : J ⬝ᵥ B=n := by
    simp only [B,n,dotProduct_add,dotProduct_smul,smul_eq_mul,ha,hb]
    ring
  have hn : t*g+x*n=1 := by
    rw [ha,hb] at he
    unfold t n
    linear_combination he
  have hh : (basis3 X A B).det=1 := by
    unfold A B
    rw [det_shift,det_change,h,hd,one_mul]
  refine ⟨t • A+x • B,(-n) • A+g • B,?_,?_,?_⟩
  · rw [det_change,hh]
    linear_combination hn
  · simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,hA,hB]
    exact hn
  · simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,hA,hB]
    ring

theorem adapted {X P : V ℤ} (hp : P ⬝ᵥ X=1) :
    ∃ U W : V ℤ, (basis3 X U W).det=1 ∧ squares X ⬝ᵥ U=1 ∧ squares X ⬝ᵥ W=0 := by
  obtain ⟨R,hR⟩ := primitive_square hp
  exact adapt hp hR

#print axioms adapted

end ThreeCubesResearch.Form

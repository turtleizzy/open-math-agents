import Dec30NXRow

/-! The unique projection onto a prescribed mark along one flag. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 2000000

def components (X : Row) : Vec ℤ := ⟨X.x,X.d.re,X.d.im⟩

theorem marked_trace {v : Vec Eis} (h : zeroLine v) {X : Row} {p : Eis}
    (hx : Link v X p) (hm : X.defect = 0) :
    triples v p = sc (denominator v) (components X) := by
  have d : (X.d.re:Eis)+W*X.d.im=X.d := by
    apply QuadraticAlgebra.ext <;> simp [W]
  have d' : (X.d.re:Eis)+star W*X.d.im=star X.d := by
    have t := congrArg star d
    simp only [star_add,star_mul,star_intCast] at t
    linear_combination t
  have e : (X.d.re:Eis)+X.d.im=X.e := by
    unfold Row.defect at hm
    exact_mod_cast (show X.d.re+X.d.im=X.e by omega)
  apply cleared h
  rw [edge_iff]
  simp only [move,d,d',e]
  exact hx

theorem marked_unique {v : Vec Eis} (h : zeroLine v) (hd : denominator v≠0)
    {X Y : Row} {p : Eis} (hx : Link v X p) (hy : Link v Y p)
    (mx : X.defect=0) (my : Y.defect=0) : X=Y := by
  have t := (marked_trace h hx mx).symm.trans (marked_trace h hy my)
  have a := mul_left_cancel₀ hd (congrArg Vec.r t)
  have b := mul_left_cancel₀ hd (congrArg Vec.s t)
  have c := mul_left_cancel₀ hd (congrArg Vec.t t)
  have d : X.d=Y.d := QuadraticAlgebra.ext b c
  have x : X.x=Y.x := a
  unfold Row.defect at mx my
  rw [d] at mx
  have e : X.e=Y.e := by omega
  cases X
  cases Y
  simp_all only

def Projects (v : Vec Eis) (X Y : Row) :=
  merge (gamma v) X.defect X (step v) = merge (gamma v) 0 Y (step v)

theorem project {v : Vec Eis} (h : zeroLine v) (hd : denominator v≠0)
    {X Y : Row} {p : Eis} (hx : Link v X p) (hy : Link v Y p)
    (my : Y.defect=0) : Projects v X Y := by
  have u := merge_link hx (step_link h) (gamma v) X.defect
  have t := merge_link hy (step_link h) (gamma v) 0
  simp only [mul_zero,add_zero] at u t
  apply marked_unique h hd u t
  · rw [delta_merge,delta_step]
    ring
  · rw [delta_merge,my]
    ring

theorem project_value {v : Vec Eis} {X Y : Row} (m : Projects v X Y)
    (e : value X=value Y) :
    value (merge (gamma v) X.defect X (step v)) = (gamma v)^3*value X := by
  rw [m,e]
  simp [merge,value,norm_formula,re_mul,im_mul]
  ring

#print axioms marked_trace
#print axioms marked_unique
#print axioms project
#print axioms project_value

end ThreeCubesResearch.NX

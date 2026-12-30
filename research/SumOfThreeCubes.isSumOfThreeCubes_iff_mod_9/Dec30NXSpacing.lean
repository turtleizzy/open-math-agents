import Dec30NXNull

/-! Spacing of integral rows in the same fiber, without assuming the target level. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 2000000

def SameAt (v : Vec Eis) (g t : ℤ) (X Y : Row) :=
  merge g t X (step v)=merge g 0 Y (step v)

theorem separate {v : Vec Eis} {X Y : Row} {p : Eis}
    (h : zeroLine v) (hk : kappa v≠0)
    (hx : Link v X p) (hy : Link v Y p) :
    SameAt v v.t.norm (X.e-Y.e) X Y := by
  let Z := merge 1 (-1) X Y
  have hz : Link v Z 0 := by simpa using merge_link hx hy 1 (-1)
  have j := null_x h hk hz
  have t := null_d h hk hz
  simp only [Z,merge,Int.cast_one,Int.cast_neg,Int.cast_add,Int.cast_mul] at j t
  unfold SameAt merge
  congr 1
  · simp only [step]
    linear_combination j
  · simp only [step,Int.cast_sub,Int.cast_zero]
    linear_combination t
  · simp only [step]
    ring

theorem same_dvd {v : Vec Eis} {X Y : Row} {g t : ℤ} (h : SameAt v g t X Y) :
    StepDiv v g t := by
  have a := congrArg Row.x h
  have b := congrArg (fun Z => Z.d.im) h
  have c := congrArg (fun Z => Z.d.re) h
  have e := congrArg Row.e h
  simp [merge,step,W,re_mul,im_mul,im_star,re_star] at a b c e
  constructor
  · exact ⟨Y.x-X.x,by linear_combination a⟩
  · exact ⟨X.d.im-Y.d.im,by linear_combination -b⟩
  · exact ⟨X.d.re-Y.d.re,by linear_combination -c⟩
  · exact ⟨X.e-Y.e,by linear_combination -e⟩

theorem same_value {v : Vec Eis} {X Y : Row} {g t : ℤ} (h : SameAt v g t X Y)
    (e : value X=value Y) :
    value (merge g t X (step v)) = g^3*value X := by
  rw [h,e]
  simp [merge,value,norm_formula,re_mul,im_mul]
  ring

theorem same_unique {v : Vec Eis} {X Y : Row} {g : ℤ} (hg : g≠0)
    (h : SameAt v g 0 X Y) : X=Y := by
  have x := congrArg Row.x h
  have d := congrArg Row.d h
  have e := congrArg Row.e h
  have ge : (g:Eis)≠0 := Int.cast_ne_zero.mpr hg
  simp [merge,hg,ge] at x d e
  cases X
  cases Y
  simp_all only

theorem spacing {v : Vec Eis} {X Y : Row} {p : Eis} (h : zeroLine v) (hk : kappa v≠0)
    (hp : Primitive v) (hx : Link v X p) (hy : Link v Y p) :
    (v.t.norm:Eis) ∣ (X.e-Y.e:ℤ)*p ∧ (v.t.norm)^2 ∣ (X.e-Y.e)^2*p.norm := by
  have q := same_dvd (separate h hk hx hy)
  exact ⟨phase_dvd q h hp hx,phase_sq q h hp hx⟩

theorem gap {v : Vec Eis} {X Y : Row} {p : Eis} (h : zeroLine v) (hk : kappa v≠0)
    (hp : Primitive v) (hx : Link v X p) (hy : Link v Y p) :
    (gamma v:Eis) ∣ (X.defect-Y.defect:ℤ)*p := by
  obtain ⟨a,ha⟩ := (spacing h hk hp hx hy).1
  have q := congrArg Row.defect (separate h hk hx hy)
  rw [delta_merge,delta_merge,delta_step] at q
  have g : v.t.norm*(X.defect-Y.defect)=(X.e-Y.e)*gamma v := by
    linear_combination q
  have f : (v.t.norm:Eis)*(X.defect-Y.defect:ℤ)=(X.e-Y.e:ℤ)*(gamma v:Eis) := by
    exact_mod_cast g
  refine ⟨a,?_⟩
  apply mul_left_cancel₀ (Int.cast_ne_zero.mpr (norm_pos (last_k hk)).ne' :
    (v.t.norm:Eis)≠0)
  linear_combination p*f+(gamma v:Eis)*ha

#print axioms separate
#print axioms spacing
#print axioms gap

end ThreeCubesResearch.NX

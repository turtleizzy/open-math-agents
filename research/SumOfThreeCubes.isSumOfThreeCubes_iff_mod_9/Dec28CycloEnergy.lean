import Dec28CycloBase

/-! Control the mixed term without division or a choice of sign for the pair sum. -/
namespace ThreeCubesResearch.CycloGap

variable {p e t R s J B : ℤ}

private theorem cross (p e t R : ℤ) :
    2*|2*p*R*t| *|e| ≤ |p| *t^2*e^2+4*|p| *R^2 := by
  simp only [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
  have u := mul_nonneg (abs_nonneg p) (sq_nonneg (|t| *|e| -2*|R|))
  rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs,sq_abs] at u
  linarith only [u]

theorem energy (eq : p*e*t^2+2*p*R*t+s*e^2+J=0) (he : e≠0)
    (hs : s≠0) (hb : 1≤B) (bs : |s|≤B)
    (hJ : |J|≤B*|p| *|e|) (hR : R^2≤B*e^2) (large : 6*B*|p|≤|e|) :
    |e| ≤ 3*|p| *t^2 ∧ |p| *t^2 ≤ 8*B*|e| := by
  have u := abs_add_le (2*p*R*t) J
  have f : |p*e*t^2|≤|s*e^2| +|2*p*R*t+J| := by
    rw [show p*e*t^2= -(s*e^2+(2*p*R*t+J)) by linear_combination eq,abs_neg]
    exact abs_add_le _ _
  have g : |s*e^2|≤|p*e*t^2| +|2*p*R*t+J| := by
    rw [show s*e^2= -(p*e*t^2+(2*p*R*t+J)) by linear_combination eq,abs_neg]
    exact abs_add_le _ _
  have ax : |p*e*t^2| =|p| *|e| *t^2 := by rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
  have ay : |s*e^2| =|s| *e^2 := by rw [abs_mul,abs_of_nonneg (sq_nonneg e)]
  rw [ax,ay] at f
  rw [ax,ay] at g
  have ep := abs_pos.mpr he
  have w : 2*|2*p*R*t| ≤ |p| *t^2*|e| +4*B*|p| *|e| := by
    apply le_of_mul_le_mul_right _ ep
    have ee : |e| *|e| =e^2 := by rw [←sq,sq_abs]
    nlinarith only [cross p e t R, mul_le_mul_of_nonneg_left hR (abs_nonneg p),
      congrArg (fun v => |p| *t^2*v) ee,congrArg (fun v => B*|p| *v) ee]
  have z : 6*B*|p| *|e| ≤ e^2 := by
    simpa [← sq] using mul_le_mul_of_nonneg_right large ep.le
  have big : 6*B*|p| *|e| ≤ B*e^2 := z.trans (le_mul_of_one_le_left (sq_nonneg _) hb)
  have ns : 1≤|s| := abs_pos.mpr hs
  constructor
  · apply le_of_mul_le_mul_right _ ep
    rw [← sq,sq_abs]
    linarith only [g,u,hJ,w,z,mul_le_mul_of_nonneg_right ns (sq_nonneg e)]
  apply le_of_mul_le_mul_right _ ep
  rw [mul_assoc (8*B),←sq,sq_abs]
  linarith only [f,u,hJ,w,big,mul_le_mul_of_nonneg_right bs (sq_nonneg e),
    mul_nonneg (by omega : 0 ≤ B) (sq_nonneg e)]

#print axioms energy

end ThreeCubesResearch.CycloGap

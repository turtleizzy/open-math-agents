import Dec30VTRingEval
import Dec30VTRingPower

/-! A compact set of representatives, and the binary cubic equation. -/
namespace ThreeCubesResearch.VT.Unit

set_option maxHeartbeats 3400000

variable {r : ℝ} {x : T}

theorem bounded (g : Root r) (h : x.N=1) (l : 1/16≤x.ev r) (u : x.ev r≤4) :
    |x.c|≤1 ∧ |x.b|≤2 ∧ |x.a|≤6 := by
  have k := formula g x
  rw [h,Int.cast_one] at k
  have q : x.factor r≤64 := by
    have p : 0≤x.factor r := by unfold T.factor;positivity
    nlinarith
  unfold T.factor at q
  have cb : 0≤(24+3*r^2)*x.B r^2 := by positivity
  have ca : 0≤3*r^2*x.B r^2 := by positivity
  have a : |x.A r|≤8 := by rw [abs_le];constructor <;> nlinarith
  have b : |x.B r|≤2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x.A r)]
  have d : |r|≤2/3 := by rw [abs_le];constructor <;> linarith [g.low,g.high]
  have i : |3*r*x.B r|≤4 := by
    rw [mul_assoc,abs_mul,abs_mul]
    norm_num
    nlinarith [mul_le_mul d b (abs_nonneg _) (by norm_num)]
  have e : (12+6*r^2)*x.c=2*x.ev r-x.A r-3*r*x.B r := by
    unfold T.ev T.A T.B
    ring
  have j : |(12+6*r^2)*x.c|≤20 := by
    rw [e,abs_le]
    rw [abs_le] at a i
    constructor <;> linarith
  rw [abs_mul,abs_of_nonneg (show 0≤12+6*r^2 by positivity)] at j
  have c : |(x.c:ℝ)|<2 := by nlinarith [abs_nonneg (x.c:ℝ),sq_nonneg r]
  have ci : |x.c|≤1 := by
    have : |x.c|<2 := by exact_mod_cast c
    omega
  have c' : |(x.c:ℝ)|≤1 := by exact_mod_cast ci
  have rc : |r*x.c|≤2/3 := by
    rw [abs_mul]
    simpa using mul_le_mul d c' (abs_nonneg _) (by norm_num)
  have b' : |(x.b:ℝ)|<3 := by
    unfold T.B at b
    rw [abs_le] at b rc
    rw [abs_lt]
    constructor <;> linarith
  have bi : |x.b|≤2 := by
    have : |x.b|<3 := by exact_mod_cast b'
    omega
  have br : |(x.b:ℝ)*r|≤2*(2/3) := by
    rw [abs_mul]
    exact mul_le_mul (show |(x.b:ℝ)|≤2 by exact_mod_cast bi) d (abs_nonneg _) (by norm_num)
  have cr : |(x.c:ℝ)*r^2|≤1*(2/3)^2 := by
    rw [abs_mul,abs_pow]
    gcongr
  have ar : |(x.a:ℝ)|≤6 := by
    unfold T.ev at l u
    rw [abs_le] at br cr ⊢
    constructor <;> linarith
  exact ⟨ci,bi,by exact_mod_cast ar⟩

theorem small (h : x.N=1) (i : |x.c|≤1 ∧ |x.b|≤2 ∧ |x.a|≤6) : x=E ∨ x=P := by
  rcases x with ⟨a,b,c⟩
  simp only [T.N] at h
  simp only [abs_le] at i
  obtain ⟨⟨cl,ch⟩,⟨bl,bh⟩,al,ah⟩ := i
  interval_cases c <;> interval_cases b <;> interval_cases a <;> norm_num at h <;> first | left;rfl | right;rfl

theorem all_units (h : x.N=1) : Orbit x := by
  obtain ⟨r,g⟩ := exists_root
  obtain ⟨y,a,l,u,b⟩ := reduce g x h
  apply b
  rcases small a (bounded g a l u) with k|k
  · exact .inl ⟨0,k⟩
  exact .inl ⟨1,by rw [pow,pow,right,k]⟩

theorem thue {a b : ℤ} (h : a^3+6*a*b^2-4*b^3=1) : a=1 ∧ b=0 := by
  have e : T.N ⟨a,b,0⟩=1 := by simpa [T.N] using h
  have t := orbit_zero (all_units e) rfl
  exact ⟨congrArg T.a t,congrArg T.b t⟩

#print axioms bounded
#print axioms all_units
#print axioms thue

end ThreeCubesResearch.VT.Unit

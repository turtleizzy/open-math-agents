import Dec27IDRadialTorsion

/-! Rotating the abscissa by a nontrivial cube root of unity gives two
independent points at the final doubling. -/
namespace ThreeCubesResearch.ID.Radial
open WeierstrassCurve.Affine CollinearMarkDivision

variable {K : Type} [Field K] [DecidableEq K] {b w : K} {P Q : (short b).Point}

def Pair (w : K) {b : K} (P Q : (short b).Point) :=
  ∃ (x y : K) (h : (short b).Nonsingular x y) (k : (short b).Nonsingular (w*x) y),
    P=Point.some x y h ∧ Q=Point.some (w*x) y k

omit [DecidableEq K] in
theorem pair_exists (hw : w^3=1) (hn : P≠0) : ∃ Q, Pair w P Q := by
  obtain _|⟨x,y,h⟩ := P
  · exact (hn rfl).elim
  have hw' : w≠0 := by intro e; simp [e] at hw
  have ns : (short b).Nonsingular (w*x) y := by
    rw [nonsingular_iff',equation_iff] at h ⊢
    simp only [short,mul_zero,zero_mul,add_zero,zero_sub,neg_ne_zero] at h ⊢
    refine ⟨by rw [mul_pow,hw,one_mul];exact h.1,?_⟩
    rcases h.2 with h|h
    · left
      rw [mul_pow,mul_left_comm]
      exact mul_ne_zero (pow_ne_zero 2 hw') h
    · exact .inr h
  exact ⟨_,x,y,h,ns,rfl,rfl⟩

theorem Pair.double (hw : w^3=1) (hn : (2:ℕ) • P≠0) (h : Pair w P Q) :
    Pair w ((2:ℕ) • P) ((2:ℕ) • Q) := by
  obtain ⟨x,y,h,k,rfl,rfl⟩ := h
  have hy : y≠(short b).negY x y := by
    intro e
    exact hn (by rw [two_nsmul,Point.add_self_of_Y_eq e])
  have hy' : y≠(short b).negY (w*x) y := by simpa [negY,short] using hy
  let s := (short b).slope x x y y
  have hs : (short b).slope (w*x) (w*x) y y=w^2*s := by
    unfold s
    rw [slope_of_Y_ne rfl hy,slope_of_Y_ne rfl hy']
    simp [short,negY]
    ring
  have xeq : (short b).addX (w*x) (w*x) (w^2*s)=w*(short b).addX x x s := by
    simp [addX,short]
    linear_combination w*s^2*hw
  have yeq : (short b).addY (w*x) (w*x) y (w^2*s)=(short b).addY x x y s := by
    unfold addY negAddY
    rw [xeq]
    simp [short,negY]
    linear_combination (s^2-3*x)*s*hw
  rw [two_nsmul,two_nsmul,Point.add_self_of_Y_ne hy,Point.add_self_of_Y_ne hy']
  have k' : (short b).Nonsingular (w*(short b).addX x x s) ((short b).addY x x y s) := by
    rw [←xeq,←yeq,←hs]
    exact nonsingular_add k k (fun bad => hy' bad.2)
  refine ⟨_,_,_,k',rfl,?_⟩
  rw [Point.some.injEq]
  exact ⟨by rw [hs,xeq],by rw [hs,yeq]⟩

theorem Pair.iterate (hw : w^3=1) (h : Pair w P Q)
    (r : ℕ) (hn : ((2:ℕ)^r) • P≠0) :
    Pair w (((2:ℕ)^r) • P) (((2:ℕ)^r) • Q) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ',mul_smul] at hn
    rw [pow_succ',mul_smul,mul_smul]
    exact Pair.double hw hn (ih (by intro e; simp [e] at hn))

theorem Pair.distinct (h2 : (2:K)≠0) (hb : b≠0) (hw : w≠1)
    (h : Pair w P Q) (hp : addOrderOf P=2) :
    addOrderOf Q=2 ∧ P≠Q := by
  obtain ⟨x,y,h,k,rfl,rfl⟩ := h
  have hy := (order_two h2 h).mp hp
  have eq : y^2=x^3+b := by simpa [equation_iff,short] using h.1
  have hx : x≠0 := by intro e; simp [e,hy] at eq; exact hb eq.symm
  refine ⟨(order_two h2 k).mpr hy,?_⟩
  intro e
  have d : x=w*x := (Point.some.inj e).1
  exact hw (mul_right_cancel₀ hx (by rw [one_mul]; exact d.symm))

#print axioms pair_exists
#print axioms Pair.double
#print axioms Pair.iterate
#print axioms Pair.distinct

end ThreeCubesResearch.ID.Radial

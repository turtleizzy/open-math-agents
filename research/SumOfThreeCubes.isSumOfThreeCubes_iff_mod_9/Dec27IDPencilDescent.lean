import Dec27IDPencilHalf

/-! Rational points on the auxiliary elliptic curve and rational roots of
the homogeneous quartic occurring at the finite poles. -/
namespace ThreeCubesResearch.ID.Pencil

theorem drop {x y : ℚ} (h : Curve x y) :
    padicValRat 2 (D y) ≤ -1 ∧ padicValRat 2 (D y) ≤ padicValRat 2 x - 2 := by
  rw [abscissa h]
  obtain ⟨hx,hy,he⟩ := h
  have hf : x*y^2=(x-6)*(x+12) := by linear_combination he
  have hn : (x-6)*(x+12)≠0 := hf ▸ mul_ne_zero hx (pow_ne_zero _ hy)
  have h6 := left_ne_zero_of_mul hn
  have h12 := right_ne_zero_of_mul hn
  have h4 : (4:ℚ)≠0 := by norm_num
  have ht : x^2+72≠0 := by positivity
  have v2 : padicValRat 2 2=1 := by
    simpa using padicValRat.self (p:=2) (by decide)
  have v3 : padicValRat 2 ((3:ℤ):ℚ)=0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (by decide),Nat.cast_zero]
  norm_num at v3
  have v4 : padicValRat 2 4 = 2 := by
    rw [show (4:ℚ)=2^2 by norm_num,padicValRat.pow,v2];norm_num
  have v6 : padicValRat 2 (-6) = 1 := by
    rw [padicValRat.neg,show (6:ℚ)=2*3 by norm_num,
      padicValRat.mul (by norm_num : (2:ℚ)≠0) (by norm_num),v2,v3];norm_num
  have v12 : padicValRat 2 12 = 2 := by
    rw [show (12:ℚ)=4*3 by norm_num,padicValRat.mul h4 (by norm_num),v4,v3];norm_num
  have v72 : padicValRat 2 72 = 3 := by
    rw [show (72:ℚ)=(-6)^2*2 by norm_num,
      padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow,v6,v2];norm_num
  have v := padicValRat.add_eq_min (p:=2) ht (pow_ne_zero 2 hx) (by norm_num)
    (by rw [v72,padicValRat.pow];norm_num;omega)
  have l := padicValRat.min_le_padicValRat_add (p:=2) (q:=x) (r:= -6)
    (by rwa [← sub_eq_add_neg])
  have r := padicValRat.min_le_padicValRat_add (p:=2) h12
  rw [v6,← sub_eq_add_neg] at l
  rw [v12] at r
  rw [mul_assoc (4*x)]
  rw [padicValRat.div (pow_ne_zero 2 ht) (mul_ne_zero (mul_ne_zero h4 hx) hn),
    padicValRat.pow,v,padicValRat.pow,v72,padicValRat.mul (mul_ne_zero h4 hx) hn,
    padicValRat.mul h4 hx,v4,padicValRat.mul h6 h12]
  norm_num
  omega

theorem impossible (j : ℕ) {x y : ℚ} (h : Curve x y) : padicValRat 2 (D y) ≤ -(j:ℤ) := by
  induction j generalizing x y with
  | zero => have := (drop h).1;omega
  | succ j ih =>
    obtain ⟨z,w,v,hz,hv,e⟩ := backward h
    have h₁ := ih hz
    have h₂ := (drop hv).2
    rw [e] at h₂
    omega

theorem rankZero {x y : ℚ} (h : y^2=x*(x-6)*(x+12)) : y=0 := by
  by_contra hy
  have hx : x≠0 := by intro hx;rw [hx] at h;exact pow_ne_zero 2 hy (by simp [h])
  have hp : Curve x (y/x) := by
    refine ⟨hx,div_ne_zero hy hx,?_⟩
    field_simp
    linear_combination h
  have := impossible ((padicValRat 2 (D (y/x))).natAbs+1) hp
  omega

def Quartic (d r : ℚ) := 3*r^4+d*r^3-3*r^2+2

theorem unique {d r t : ℚ} (hr : Quartic d r=0) (ht : Quartic d t=0) : r=t := by
  by_contra h
  unfold Quartic at *
  have e : 2*(r-t)^2=3*r*t*(r*t-1)*(r*t+2) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination r^3*ht-t^3*hr
  have hy := rankZero (x:=6*r*t) (y:=12*(r-t)) (by linear_combination 72*e)
  exact h (by linarith)

#print axioms rankZero
#print axioms unique
end ThreeCubesResearch.ID.Pencil

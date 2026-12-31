import Dec30VTOutside

/-! Classification of normalized quartic identities with two independent support lines. -/
namespace ThreeCubesResearch.VT.Shape

set_option maxHeartbeats 1650000

variable {a b p q z : ℚ}

/-- The factors stripped of cubes are s, b²t and b(st)².
    The equation is multiplied through by b to remove the denominator in q/b. -/
def Quartic (a b p q z : ℚ) : Prop :=
  ∀ s t : ℚ, b*s*(s+p*t)^3 + t*(q*s+b*t)^3 + b^2*s^2*t^2*z^3 =
    b*(s^2+a*s*t+b*t^2)^2

theorem coefficients (hb : b ≠ 0) : Quartic a b p q z ↔
    3*b*p+q^3=2*b*a ∧ 3*b*q+p^3=2*b*a ∧ b*z^3=a^2+2*b-3*p^2-3*q^2 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h 1 1 - h 1 (-1) / 3 - h 1 2 / 6
    · apply mul_left_cancel₀ hb
      linear_combination h 1 2 / 6 - h 1 1 / 2 - h 1 (-1) / 6
    apply mul_left_cancel₀ hb
    linear_combination h 1 1 / 2 + h 1 (-1) / 2
  rintro ⟨h,i,j⟩ s t
  linear_combination s^3*t*h + b*s*t^3*i + b*s^2*t^2*j

private theorem four (x y : ℚ) (h : 4*x^3=y^3) : y=0 := by
  by_contra hn
  apply Index.two_nc (2*x/y)
  push_cast
  field_simp
  linear_combination h

theorem symmetric (hb : b ≠ 0) (h : Quartic a b p q z) : p=q := by
  obtain ⟨i,j,k⟩ := (coefficients hb).mp h
  by_contra ne
  have F : p^2+p*q+q^2=3*b := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination j - i
  have G : 2*b*a=6*b*(p+q)-(p+q)^3 := by
    linear_combination -i + (p+2*q)*F
  have e : (p+q)^2-4*b=0 := by
    apply four (b*z)
    linear_combination 4*b^2*k + (2*b*a+6*b*(p+q)-(p+q)^3)*G - 24*b^2*F
  have w : (p-q)^2=0 := by linear_combination 4*F - 3*e
  exact pow_ne_zero 2 (sub_ne_zero.mpr ne) w

private theorem middle {h : ℚ} (hb : b≠0) (hp : p^2=b*h) (ha : 2*a=p*(3+h)) :
    b*z^3=a^2+2*b-3*p^2-3*p^2 ↔ 4*z^3=(h-1)^2*(h+8) := by
  constructor
  · intro k
    apply mul_left_cancel₀ hb
    linear_combination 4*k + (2*a+p*(3+h))*ha + ((3+h)^2-24)*hp
  intro k
  apply mul_left_cancel₀ (by norm_num : (4:ℚ)≠0)
  linear_combination b*k - (2*a+p*(3+h))*ha - ((3+h)^2-24)*hp

theorem classify (hb : b ≠ 0) (hz : z ≠ 0) :
    Quartic a b p q z ↔ p=q ∧ ∃ h m : ℚ,
      p^2=b*h ∧ 2*a=p*(3+h) ∧ z=m*(h-1) ∧ (4*m^3-1)*h=4*m^3+8 := by
  constructor
  · intro g
    have e := symmetric hb g
    subst q
    obtain ⟨i,_,k⟩ := (coefficients hb).mp g
    let h := p^2/b
    have hp : p^2=b*h := by dsimp [h]; field_simp
    have ha : 2*a=p*(3+h) := by
      apply mul_left_cancel₀ hb
      linear_combination -i + p*hp
    have zz := (middle hb hp ha).mp k
    have hn : h-1≠0 := by
      intro t
      rw [t] at zz
      exact (by positivity : 4*z^3≠0) (by simpa using zz)
    refine ⟨rfl,h,z/(h-1),hp,ha,(div_mul_cancel₀ _ hn).symm,?_⟩
    field_simp
    linear_combination (h-1)*zz
  rintro ⟨rfl,h,m,hp,ha,rfl,hm⟩
  have i : 3*b*p+p^3=2*b*a := by linear_combination p*hp - b*ha
  refine (coefficients hb).mpr ⟨i,i,(middle hb hp ha).mpr ?_⟩
  linear_combination (h-1)^2*hm


/-- Recover the normalization at any nonzero level from the cube product. -/
theorem classify_level {n c e d : ℚ} (hd : d≠0) (prod : n*c*e=d^3)
    (g : ∀ s t : ℚ, n*s*(s+p*t)^3+c*t*(q*s+t)^3+e*s^2*t^2 =
      n*(s^2+a*s*t+b*t^2)^2) :
    c=n*b^2 ∧ b≠0 ∧ p=b*q ∧ ∃ h m : ℚ,
      p^2=b*h ∧ 2*a=p*(3+h) ∧ d=n*b*m*(h-1) ∧ (4*m^3-1)*h=4*m^3+8 := by
  have h : c=n*b^2 := by simpa using g 0 1
  subst c
  have hn : n≠0 := by intro i;exact pow_ne_zero 3 hd (by simp [←prod,i])
  have hb : b≠0 := by intro i;exact pow_ne_zero 3 hd (by simp [←prod,i])
  let z := d/(n*b)
  have hz : z≠0 := div_ne_zero hd (mul_ne_zero hn hb)
  have zz : e=n*b*z^3 := by
    dsimp [z]
    field_simp
    linear_combination prod
  have f : Quartic a b p (b*q) z := by
    intro s t
    apply mul_left_cancel₀ hn
    linear_combination b*g s t - b*s^2*t^2*zz
  obtain ⟨eq,r,m,j,k,l,w⟩ := (classify hb hz).mp f
  refine ⟨rfl,hb,eq,r,m,j,k,?_,w⟩
  dsimp [z] at l
  field_simp at l
  linear_combination l

#print axioms classify_level

#print axioms classify

end ThreeCubesResearch.VT.Shape

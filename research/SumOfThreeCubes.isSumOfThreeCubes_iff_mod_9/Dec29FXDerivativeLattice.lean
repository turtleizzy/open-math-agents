import Dec29FXClusterJets

/-! The integral linear change for the tangent lattice of a pair of planar rows.
The differential of a character has coefficients a and b with a + t*b = g.
The letters U,V are the two columns of a planar basis. -/
namespace ThreeCubesResearch.FX.Derivative

abbrev Col := ℤ × ℤ

def wedge (U V : Col) := U.1 * V.2 - U.2 * V.1

def Small (B : ℤ) (U : Col) : Prop := |U.1| ≤ B ∧ |U.2| ≤ B

def BasisAt (Q t : ℤ) (U V : Col) : Prop :=
  Q ∣ V.1 - t*U.1 ∧ Q ∣ V.2 - t*U.2

def Tangent (Q a b : ℤ) (U V X Y Z : Col) : Prop :=
  wedge V X = wedge U Y ∧
    Q ∣ Z.1 - a*X.1 - b*Y.1 ∧ Q ∣ Z.2 - a*X.2 - b*Y.2

def last (t a b u v w r s : ℤ) : ℤ :=
  s - t*r - a*(v-t*u) - b*(w-t*v)

def Five (Q t a b u v w r s : ℤ) : Prop :=
  Q ∣ v-t*u ∧ Q ∣ w-t*v ∧ Q ∣ r-(a+t*b)*u ∧ Q^2 ∣ last t a b u v w r s

variable {Q D t a b u v w r s H K : ℤ} {U V X Y Z : Col}

lemma BasisAt.shift (h : BasisAt Q t U V) (X : Col) :
    Q ∣ wedge V X - t*wedge U X := by
  convert dvd_sub (dvd_mul_of_dvd_left h.1 X.2) (dvd_mul_of_dvd_left h.2 X.1) using 1 <;> try rfl
  unfold wedge
  ring

theorem Tangent.five (h : Tangent Q a b U V X Y Z) (hM : BasisAt Q t U V) :
    Five Q t a b (wedge U X) (wedge U Y) (wedge V Y) (wedge U Z) (wedge V Z) := by
  have hv : Q ∣ wedge U Y - t*wedge U X := h.1 ▸ hM.shift X
  refine ⟨hv, hM.shift Y, ?_, ?_⟩
  · have hn := dvd_sub (dvd_mul_of_dvd_right h.2.2 U.1)
      (dvd_mul_of_dvd_right h.2.1 U.2)
    convert dvd_add hn (dvd_mul_of_dvd_right hv b) using 1 <;> try rfl
    unfold wedge
    ring
  · rw [sq]
    have hn := dvd_sub (mul_dvd_mul hM.1 h.2.2) (mul_dvd_mul hM.2 h.2.1)
    convert hn using 1 <;> try rfl
    have h1 := h.1
    unfold last
    unfold wedge at h1 ⊢
    linear_combination a * h1

lemma wedge_resolve (U V X : Col) :
    wedge U V * X.1 = wedge U X * V.1 - wedge V X * U.1 ∧
    wedge U V * X.2 = wedge U X * V.2 - wedge V X * U.2 := by
  unfold wedge
  constructor <;> ring

lemma wedge_zero (h : wedge U V ≠ 0) (hU : wedge U X = 0) (hV : wedge V X = 0) :
    X = 0 := by
  have h' := wedge_resolve U V X
  rw [hU,hV] at h'
  ext
  · exact (mul_eq_zero.mp (by simpa using h'.1 : wedge U V * X.1 = 0)).resolve_left h
  · exact (mul_eq_zero.mp (by simpa using h'.2 : wedge U V * X.2 = 0)).resolve_left h

lemma Small.wedge_le (h : Small H U) (k : Small K V) :
    |wedge U V| ≤ 2*H*K := by
  unfold wedge
  calc
    _ ≤ |U.1*V.2| + |U.2*V.1| := abs_sub _ _
    _ ≤ H*K + H*K := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul h.1 k.2 (abs_nonneg _) ((abs_nonneg _).trans h.1))
        (mul_le_mul h.2 k.1 (abs_nonneg _) ((abs_nonneg _).trans h.2))
    _ = _ := by ring

def Excludes (Q t a b B : ℤ) : Prop :=
  ∀ u v w r s, Five Q t a b u v w r s →
    |u| ≤ B → |v| ≤ B → |w| ≤ B → |r| ≤ B → |s| ≤ B →
    u = 0 ∧ v = 0 ∧ w = 0 ∧ r = 0 ∧ s = 0

theorem Excludes.tangent (h : Excludes Q t a b (2*H*K))
    (hb : BasisAt Q t U V) (hd : wedge U V ≠ 0)
    (hU : Small H U) (hV : Small H V)
    (hT : Tangent Q a b U V X Y Z)
    (hX : Small K X) (hY : Small K Y) (hZ : Small K Z) :
    X = 0 ∧ Y = 0 ∧ Z = 0 := by
  obtain ⟨hu,hv,hw,hr,hs⟩ := h _ _ _ _ _ (hT.five hb)
    (hU.wedge_le hX) (hU.wedge_le hY) (hV.wedge_le hY) (hU.wedge_le hZ) (hV.wedge_le hZ)
  exact ⟨wedge_zero hd hu (hT.1.trans hv), wedge_zero hd hv hw, wedge_zero hd hr hs⟩

lemma Five.shifts (h : Five Q t a b u v w r s) :
    Q ∣ r - a*u - b*v ∧ Q ∣ s-t*r := by
  constructor
  · convert dvd_sub h.2.2.1 (dvd_mul_of_dvd_right h.1 b) using 1 <;> try rfl
    ring
  · have L := (show Q ∣ Q^2 by exact ⟨Q, by ring⟩).trans h.2.2.2
    convert dvd_add (dvd_add L (dvd_mul_of_dvd_right h.1 a))
      (dvd_mul_of_dvd_right h.2.1 b) using 1 <;> try rfl
    unfold last
    ring

lemma BasisAt.solve (h : BasisAt D t U V) (hd : wedge U V = D)
    (h0 : D ≠ 0) (huv : D ∣ v-t*u) :
    ∃ X, wedge U X = u ∧ wedge V X = v := by
  have h₁ : D ∣ u*V.1-v*U.1 := by
    convert dvd_sub (dvd_mul_of_dvd_right h.1 u) (dvd_mul_of_dvd_left huv U.1) using 1 <;> try rfl
    ring
  have h₂ : D ∣ u*V.2-v*U.2 := by
    convert dvd_sub (dvd_mul_of_dvd_right h.2 u) (dvd_mul_of_dvd_left huv U.2) using 1 <;> try rfl
    ring
  obtain ⟨x₁,hx₁⟩ := h₁
  obtain ⟨x₂,hx₂⟩ := h₂
  refine ⟨(x₁,x₂), ?_, ?_⟩
  · apply mul_left_cancel₀ h0
    simp only [wedge] at hd ⊢
    linear_combination U.2 * hx₁ - U.1 * hx₂ + u * hd
  · apply mul_left_cancel₀ h0
    simp only [wedge] at hd ⊢
    linear_combination V.2 * hx₁ - V.1 * hx₂ + v * hd

private theorem recover {U₁ V₁ x y z : ℤ}
    (h0 : D ≠ 0) (ht : D ∣ V₁ - t*U₁)
    (hx : D*x = u*V₁ - v*U₁) (hy : D*y = v*V₁ - w*U₁)
    (hz : D*z = r*V₁ - s*U₁) (h : Five D t a b u v w r s) :
    D ∣ z-a*x-b*y := by
  have l : D*D ∣ D*(z-a*x-b*y) := by
    have q := h.2.2.2
    rw [sq] at q
    convert dvd_sub (mul_dvd_mul h.shifts.1 ht) (dvd_mul_of_dvd_left q U₁) using 1 <;> try rfl
    unfold last
    linear_combination hz - a * hx - b * hy
  exact (mul_dvd_mul_iff_left h0).mp l

/-- No loss in the reverse change when Q equals the determinant. -/
theorem Five.tangent (h : Five D t a b u v w r s) (hb : BasisAt D t U V)
    (hd : wedge U V = D) (h0 : D ≠ 0) :
    ∃ X Y Z, Tangent D a b U V X Y Z ∧
      wedge U X = u ∧ wedge U Y = v ∧ wedge V Y = w ∧ wedge U Z = r ∧ wedge V Z = s := by
  obtain ⟨X,hx,hx'⟩ := hb.solve hd h0 h.1
  obtain ⟨Y,hy,hy'⟩ := hb.solve hd h0 h.2.1
  obtain ⟨Z,hz,hz'⟩ := hb.solve hd h0 h.shifts.2
  have hx₀ := wedge_resolve U V X
  have hy₀ := wedge_resolve U V Y
  have hz₀ := wedge_resolve U V Z
  rw [hd,hx,hx'] at hx₀
  rw [hd,hy,hy'] at hy₀
  rw [hd,hz,hz'] at hz₀
  exact ⟨X,Y,Z,⟨hx'.trans hy.symm, recover h0 hb.1 hx₀.1 hy₀.1 hz₀.1 h,
    recover h0 hb.2 hx₀.2 hy₀.2 hz₀.2 h⟩,hx,hy,hy',hz,hz'⟩

#print axioms Tangent.five
#print axioms Excludes.tangent
#print axioms Five.tangent

end ThreeCubesResearch.FX.Derivative

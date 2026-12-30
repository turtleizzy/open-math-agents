import Dec30IXCross

/-! Positive Pell units with prescribed residues at two and three. -/
namespace ThreeCubesResearch.IX.Cross

set_option maxHeartbeats 800000

private theorem noSquare (v N : ℤ) :
    ¬IsSquare (delta v * (3*N+1)^2) := by
  rintro ⟨b,hb⟩
  have e : delta v * (3*N+1)^2 =
      9*((54*v-3)*N^2+(36*v-2)*N+6*v) - 3 := by
    unfold delta
    ring
  rw [e] at hb
  obtain ⟨q, r⟩ : ∃ q : ℤ, b=3*q ∨ b=3*q+1 ∨ b=3*q+2 :=
    ⟨b/3, by omega⟩
  rcases r with r | r | r <;> rw [r] at hb <;> ring_nf at hb <;> omega

private theorem doublePell (D a b : ℤ) (e : a^2 - D*b^2 = 1) :
    (1+2*D*b^2)^2 - D*(2*a*b)^2 = 1 := by
  linear_combination -4 * D * b^2 * e

private theorem triplePell (D u w : ℤ) (e : u^2 - D*w^2 = 1) :
    (u*(u^2+3*D*w^2))^2-D*(w*(3*u^2+D*w^2))^2=1 := by
  rw [show (u*(u^2+3*D*w^2))^2-D*(w*(3*u^2+D*w^2))^2 = (u^2-D*w^2)^3 by ring,
    e, one_pow]

/-- Positive units with the first coefficient arbitrarily large
and the required fixed residues in both coefficients. -/
theorem units (v N : ℤ) (hv : 0 < v) (hn : 0 ≤ N) :
    ∃ A B : ℤ, A^2 - delta v*B^2=1 ∧ N < A ∧ 0 < B ∧
      (∃ h : ℤ, A=1+9*h) ∧ (∃ h : ℤ, B=6*h) := by
  have hd : 0 < delta v := by unfold delta; omega
  obtain ⟨p, ha, hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (show 0 < delta v * (3*N+1)^2 by positivity) (noSquare v N)
  let D := delta v
  let a := p.x
  let b := (3*N+1)*p.y
  have ha' : 1 < a := ha
  have hb : N < b := by
    unfold b
    nlinarith [mul_nonneg hn (show 0 ≤ p.y - 1 by omega)]
  have e : a^2 - D*b^2 = 1 := by
    unfold a b D
    rw [mul_pow, ← mul_assoc]
    exact p.prop
  let u := 1+2*D*b^2
  let w := 2*a*b
  have hd' : 0 < D := hd
  have hbu : N < u := by
    have : b ≤ D*b^2 := by
      calc
        b ≤ b^2 := by nlinarith
        _ ≤ D*b^2 := by nlinarith [mul_nonneg (show 0 ≤ D-1 by omega) (sq_nonneg b)]
    unfold u
    rw [mul_assoc]
    omega
  have hu : 0 < u := by omega
  have hw : 0 < w := by
    unfold w
    have : 0 < b := by omega
    have : 0 < a := by omega
    positivity
  refine ⟨u*(u^2+3*D*w^2), w*(3*u^2+D*w^2), triplePell D u w (doublePell D a b e),
    hbu.trans_le ?_, by positivity, ?_, ?_⟩
  · have t : 1 ≤ u^2+3*D*w^2 := by
      have : 0 < 3*D*w^2 := by positivity
      nlinarith
    simpa using mul_le_mul_of_nonneg_left t hu.le
  · let z := (18*v-1)*b^2
    refine ⟨2*z+12*z^2+24*z^3+u*(18*v-1)*w^2, ?_⟩
    unfold u z D delta
    ring
  · refine ⟨a*b*(u^2+(18*v-1)*w^2), ?_⟩
    unfold w D delta
    ring

#print axioms units

end ThreeCubesResearch.IX.Cross

import Dec29FiniteEliminate

/-! Recover one coordinate square with no divisibility assumptions on the normal. -/
namespace ThreeCubesResearch.FiniteLift

def Noncube (n : ℤ) : Prop := ∀ x : ℤ, n ≠ x^3

variable {n a b c s D x y z w : ℤ}

theorem Noncube.primitive (h : Noncube n) (ne : s ≠ 0) : s^3 ≠ n*a^3 := by
  intro e
  have aa : a ≠ 0 := by
    intro t
    exact pow_ne_zero 3 ne (by simpa [t] using e)
  have d := (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp
    (show a^3 ∣ s^3 by rw [e]; exact dvd_mul_left _ _)
  obtain ⟨k,rfl⟩ := d
  rw [mul_pow,mul_comm (a^3)] at e
  exact h k (mul_right_cancel₀ (pow_ne_zero 3 aa) e.symm)

theorem multiply_sq {m : ℤ} (a0 : s*x^2 ≡ n*a [ZMOD m]) :
    s*(a*x)^2 ≡ n*a^3 [ZMOD m] := by
  have h := a0.mul_right (a^2)
  rwa [show s*x^2*a^2=s*(a*x)^2 by ring, show n*a*a^2=n*a^3 by ring] at h

theorem one_sq (nc : Noncube n) (ne : s ≠ 0)
    (hn : Small D 1 n) (hs : Small D 4 s) (ha : Small D 1 a)
    (hb : Small D 1 b) (hc : Small D 1 c) (hw : Small D 72 w)
    (near : w ≡ x [ZMOD D^128]) (aff : a*x+b*y+c*z=s)
    (ex : s*x^2 ≡ n*a [ZMOD D^512]) (ey : s*y^2 ≡ n*b [ZMOD D^512])
    (ez : s*z^2 ≡ n*c [ZMOD D^512]) : s*w^2=n*a := by
  by_cases za : a=0
  · subst a
    have d : D^512 ∣ s*x^2 := Int.modEq_zero_iff_dvd.mp (by simpa using ex)
    have k : D^128 ∣ s*x := by
      apply half_square (k:=512) _ (by decide)
      rw [mul_pow,pow_two s,mul_assoc]
      exact dvd_mul_of_dvd_right d _
    have q := (hs.mul hw).vanish (by decide : 4+72<128) ((near.mul_left s).dvd_iff.mpr k)
    rw [(mul_eq_zero.mp q).resolve_left ne]
    ring
  let A := n*a^3
  let B := n*b^3
  let C := n*c^3
  have h := eliminate aff (multiply_sq ex) (multiply_sq ey) (multiply_sq ez)
  obtain ⟨br,bq⟩ := bounds hn.ten hs (hn.mul (ha.pow 3)) (hn.mul (hb.pow 3))
    (hn.mul (hc.pow 3))
  let L := 4*s^2*R s A B C*a
  have bl : Small D 25 L :=
    (((Small.num hn.ten (by decide : |(4:ℤ)|≤10)).mul (hs.pow 2)).mul br).mul ha
  have e : L*x ≡ Q s A B C [ZMOD D^512] := by
    unfold L
    rw [mul_assoc _ a x]
    exact h
  have w0 := (bl.mul hw).eq bq (by decide : max (25+72) 32+1<128)
    ((near.mul_left L).trans (e.of_dvd (pow_dvd_pow D (by decide))))
  have ln : L≠0 := by
    have rn : R s A B C ≠0 := by
      intro r
      have q : Q s A B C=0 := by rw [←w0]; simp [L,r]
      exact (exceptional r q).elim (nc.primitive ne) (nc.primitive ne)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 ne)) rn) za
  have ew : L*w ≡ L*x [ZMOD D^512] := by rw [w0]; exact e.symm
  have m : L*w*w ≡ L*x*x [ZMOD D^512] := (ew.mul_right w).trans (by
    rw [mul_right_comm L x w]
    exact ew.mul_right x)
  rw [mul_assoc L w w,mul_assoc L x x,←sq w,←sq x] at m
  have es : s*(L*w^2) ≡ L*(n*a) [ZMOD D^512] := (m.mul_left s).trans (by rw [mul_left_comm s L]; exact ex.mul_left L)
  rw [mul_left_comm s L] at es
  exact mul_left_cancel₀ ln ((bl.mul (hs.mul (hw.pow 2))).eq (bl.mul (hn.mul ha))
    (by decide) es)

#print axioms one_sq

end ThreeCubesResearch.FiniteLift

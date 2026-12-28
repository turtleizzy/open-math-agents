import Dec28BinaryLocal

/-! One arithmetic progression in the last shift fits all primes at once. -/
namespace ThreeCubesResearch.BinaryRoot

variable {n m q b t r l u v : ℤ}

def Fit (m q b r l : ℤ) : Prop :=
  m*b*q ∣ l ∧ r ∣ q*l-2 ∧
    ((¬3∣r ∧ 9∣l) ∨ (3∣r ∧ 9∣q*l-2))

theorem choose_fit (hc : IsCoprime u v) (h : q ∣ u) :
    ∃ l : ℤ, u∣l ∧ v∣q*l-2 := by
  have cp := (hc.of_isCoprime_of_dvd_left h).mul_left hc
  obtain ⟨a,d,e⟩ := cp
  exact ⟨u*(2*a),dvd_mul_right ..,-2*d,by linear_combination 2*e⟩

theorem Chart.fit (h : Chart n m q b r t) : ∃ l, Fit m q b r l := by
  by_cases hr : 3∣r
  · obtain ⟨l,a,e⟩ := choose_fit ((nine_cop h.third).symm.mul_right h.unit)
      (dvd_mul_left q (m*b))
    exact ⟨l,a,dvd_trans (dvd_mul_left r 9) e,Or.inr
      ⟨hr,dvd_trans (dvd_mul_right 9 r) e⟩⟩
  obtain ⟨l,a,e⟩ := choose_fit ((nine_cop hr).mul_left h.unit)
    (dvd_trans (dvd_mul_left q (m*b)) (dvd_mul_left _ 9))
  exact ⟨l,dvd_trans (dvd_mul_left _ 9) a,e,
    Or.inl ⟨hr,dvd_trans (dvd_mul_right 9 _) a⟩⟩

theorem Fit.move (h : Fit m q b r l) (j : ℤ) : Fit m q b r (l+9*m*b*q*r*j) := by
  obtain ⟨⟨a,ha⟩,⟨d,hd⟩,c⟩ := h
  refine ⟨⟨a+9*r*j,by linear_combination ha⟩,
    ⟨d+9*m*b*q^2*j,by linear_combination hd⟩,?_⟩
  rcases c with ⟨ne,⟨s,hs⟩⟩|⟨dv,⟨s,hs⟩⟩
  · exact Or.inl ⟨ne,s+m*b*q*r*j,by linear_combination hs⟩
  exact Or.inr ⟨dv,s+m*b*q^2*r*j,by linear_combination hs⟩

theorem at_neg (eq : r ≡ -q [ZMOD 3]) (hl : 9∣l) : rem q r l ≡ q^3 [ZMOD 9] := by
  obtain ⟨a,ha⟩ := eq.dvd
  obtain ⟨c,rfl⟩ := hl
  rw [show r= -q-3*a by omega]
  unfold rem
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-3*a*(q+a)^2-3*c*basic q (-q-3*a)^2
    -27*c^2*(-q-3*a)^3*basic q (-q-3*a)-81*c^3*(-q-3*a)^6,?_⟩
  unfold binary
  ring

theorem at_zero (hr : 3∣r) (hl : 9∣q*l-2) : rem q r l ≡ (-q)^3 [ZMOD 9] := by
  obtain ⟨a,rfl⟩ := hr
  have h : (q:ZMod 9)*l=2 := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr hl
    push_cast at e
    exact sub_eq_zero.mp e
  apply (ZMod.intCast_eq_intCast_iff _ _ 9).mp
  unfold rem binary basic
  push_cast
  have test : ∀ q l a : ZMod 9, q*l=2 →
    (3*a)^3-3*q*(3*a)^2+5*q^3-3*l*(q^2+q*(3*a)-(3*a)^2)^2
      -3*l^2*(3*a)^3*(q^2+q*(3*a)-(3*a)^2)-l^3*(3*a)^6=(-q)^3 := by decide
  exact test q l a h

end ThreeCubesResearch.BinaryRoot

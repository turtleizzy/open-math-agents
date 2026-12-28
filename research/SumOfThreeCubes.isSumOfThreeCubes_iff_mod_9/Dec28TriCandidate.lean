import Dec28TriClose

/-! One remaining test, allowing a multiplier up to the angular precision. -/
namespace ThreeCubesResearch.ThreeNorms

variable {n Y d H X Z t a b c w : ℤ}

structure Candidate (n Y d H X Z t a b c : ℤ) : Prop where
  info : Shares n Y d H X Z a b c ∨ Shares n Y d H X Z a c b
  close : Close H d X Z t
  short : Light H (Q (-Z) Y)

theorem Shares.choose (s : Shares n Y d H X Z a b c) (r : Close H d X Z t) :
    Candidate n Y d H X Z t a b c ∨ Candidate n Y d H Z X t a b c := by
  rcases choose_light s.pair s.norm r.pos Y with g|g
  · exact Or.inl ⟨Or.inl s,r,g⟩
  exact Or.inr ⟨Or.inr s.flip,r.flip,g⟩

theorem Candidate.iff_test (s : Candidate n Y d H X Z t a b c)
    (nz : w ≠ 0) (sm : w^2 ≤ t^2) :
    Q (-Z) Y ∣ w*((-X)^3-n) ↔ n=(-X)^3+(-Z)^3+Y^3 := by
  have h : Q X Z = H ∧ R n (-X) (-Z) Y = (d-X-Z)*H :=
    s.info.elim (fun e => ⟨e.norm,e.error⟩) (fun e => ⟨e.norm,e.error⟩)
  have add := dvd_mul_of_dvd_right (divides (-Z) Y) w
  constructor
  · intro dv
    have f : Q (-Z) Y ∣ w*(d-X-Z)*H := by
      rw [mul_assoc w,← h.2,show R n (-X) (-Z) Y = (-X)^3-n+((-Z)^3+Y^3)
        by unfold R;ring,mul_add]
      exact dvd_add dv add
    have z := (mul_eq_zero.mp (shrink s.short s.close.pos
      (s.close.lower h.1 Y) (s.close.small sm) f)).resolve_left nz
    have q := h.2
    rw [z,zero_mul] at q
    exact (sub_eq_zero.mp q).symm
  intro e
  rw [e,show (-X)^3-((-X)^3+(-Z)^3+Y^3) = -((-Z)^3+Y^3) by ring,mul_neg]
  exact dvd_neg.mpr add

#print axioms Shares.choose
#print axioms Candidate.iff_test

end ThreeCubesResearch.ThreeNorms

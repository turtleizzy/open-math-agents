import Dec30IXHallNorm

/-! Lifting the displacement at three while retaining the normalized norm modulus. -/
namespace ThreeCubesResearch.IX.Hall

set_option maxHeartbeats 1500000

/-- The progression preserving the normalized resultant. -/
structure State (n A L b w : ℤ) : Prop where
  coeff : b ≡ 1 [ZMOD 6]
  mod : w ≡ 1 [ZMOD 3*L]
  norm : R (4*n) (b^6) = A*w

variable {n A L b w : ℤ}

private theorem increment (b m q : ℤ) :
    (b+3*m*q)^6 ≡ b^6 + 18*m*b^5*q [ZMOD 27*m*q] := by
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-m*q*(5*b^4 + 20*b^3*m*q + 45*b^2*m^2*q^2 + 54*b*m^3*q^3 + 27*m^4*q^4),
    by ring⟩

private theorem push (b m A L z : ℤ) :
    (b+3*m*(A*L*z))^6 ≡ b^6 [ZMOD 9*m*A*L] := by
  apply ((increment b m (A*L*z)).of_dvd (show 9*m*A*L ∣ 27*m*(A*L*z)
    from ⟨3*z,by ring⟩)).trans
  exact Int.modEq_iff_dvd.mpr ⟨-2*b^5*z, by ring⟩

private theorem digit (hb : b ≡ 1 [ZMOD 6]) (ha : A ≡ 1 [ZMOD 3])
    (hl : L ≡ 1 [ZMOD 3]) (m z : ℤ) :
    (b+3*m*(A*L*z))^6 ≡ b^6 + 18*m*z [ZMOD 27*m] := by
  have e := ((((hb.of_dvd (by decide : (3:ℤ) ∣ 6)).pow 5).mul ha).mul hl)
  obtain ⟨r,hr⟩ := e.dvd
  apply ((increment b m (A*L*z)).of_dvd (dvd_mul_right _ _)).trans
  exact Int.modEq_iff_dvd.mpr ⟨2*z*r, by linear_combination 18*m*z*hr⟩

private theorem stable {v w u m : ℤ} (h : v ≡ w [ZMOD 9*m*u]) :
    v^6 ≡ w^6 [ZMOD 27*m] := by
  obtain ⟨r,hr⟩ := h.symm.dvd
  have e : v = w + 3*m*(3*u*r) := by linear_combination hr
  rw [e]
  apply ((increment w m (3*u*r)).of_dvd (dvd_mul_right _ _)).trans
  exact Int.modEq_iff_dvd.mpr ⟨-2*w^5*u*r,by ring⟩

theorem State.move (s : State n A L b w) (hl : 2 ∣ L) (m z : ℤ) :
    ∃ v : ℤ, State n A L (b+3*m*(A*L*z)) v ∧ v ≡ w [ZMOD 9*m*L] := by
  have h := modR (Int.ModEq.refl (4*n)) (push b m A L z).symm
  obtain ⟨r,hr⟩ := h.dvd
  let v := w+9*m*L*r
  have e : v ≡ w [ZMOD 9*m*L] := Int.modEq_iff_dvd.mpr ⟨-r,by unfold v; ring⟩
  refine ⟨v,⟨?_,?_,?_⟩,e⟩
  · obtain ⟨k,hk⟩ := hl
    apply Int.ModEq.trans _ s.coeff
    exact Int.modEq_iff_dvd.mpr ⟨-m*A*k*z,by rw [hk];ring⟩
  · exact (e.of_dvd (show 3*L ∣ 9*m*L from ⟨3*m,by ring⟩)).trans s.mod
  · unfold v
    linear_combination hr + s.norm

theorem State.lift_digit (s : State n A L b w) (hl : 2 ∣ L)
    (ha : A ≡ 1 [ZMOD 3]) (hl' : L ≡ 1 [ZMOD 3]) (m : ℤ)
    (h : 9*m ∣ w^6 - 13*b^6 - 4*n) :
    ∃ c v : ℤ, State n A L c v ∧ 9*(3*m) ∣ v^6 - 13*c^6 - 4*n := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨v,hv,e⟩ := s.move hl m (-r)
  refine ⟨_,v,hv,?_⟩
  obtain ⟨p,hp⟩ := (stable e).dvd
  obtain ⟨q,hq⟩ := (digit s.coeff ha hl' m (-r)).dvd
  exact ⟨9*r-p+13*q,by linear_combination hr - hp + 13*hq⟩

theorem State.large (s : State n A L b w) (hl : 2 ∣ L) (ha : 0 < A) (hl' : 0 < L)
    {m : ℤ} (hm : 0 < m) (h : 3*m ∣ w^6 - 13*b^6 - 4*n) (Z : ℤ) :
    ∃ c v : ℤ, Z < c ∧ State n A L c v ∧ 3*m ∣ v^6 - 13*c^6 - 4*n := by
  let z := |Z-b|+1
  obtain ⟨v,hv,e⟩ := s.move hl m z
  refine ⟨_,v,?_,hv,?_⟩
  · have hz : Z-b < z := by have := le_abs_self (Z-b); unfold z; omega
    have hp : 0 < 3*m*A*L := by positivity
    have hle : z ≤ 3*m*A*L*z :=
      le_mul_of_one_le_left (by unfold z; positivity) (by omega)
    rw [show 3*m*(A*L*z) = 3*m*A*L*z by ring]
    omega
  · have a := (stable e).of_dvd (show 3*m ∣ 27*m from ⟨9,by ring⟩)
    have d := (push b m A L z).of_dvd (show 3*m ∣ 9*m*A*L from ⟨3*A*L,by ring⟩)
    exact ((a.sub (d.mul_left 13)).sub_right (4*n)).dvd_iff.mpr h

#print axioms State.lift_digit
#print axioms State.large

end ThreeCubesResearch.IX.Hall

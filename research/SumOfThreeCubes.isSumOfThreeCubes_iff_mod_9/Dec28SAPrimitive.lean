import Dec28SAAllCRT

/-! The second sextic factor controls the existence of a fully primitive inner parameter. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D r Y d : ℤ} {U : Vec ℤ} {M V : Eis}

theorem split_mod_one_nat (m : ℕ) (h : Split m) : (m:ℤ) ≡ 1 [ZMOD 3] := by
  induction m using Nat.recOnMul with
  | zero => exact False.elim (by have := h 2 Nat.prime_two (by simp); contradiction)
  | one => simp
  | prime p hp =>
    have e := h p hp (dvd_refl _)
    change (p:ℤ)%3=1%3
    exact_mod_cast e
  | mul a b ha hb =>
    rw [Nat.cast_mul] at h ⊢
    have ea := ha (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _))
    have eb := hb (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))
    simpa using ea.mul eb

theorem split_mod_one (hn : 0 < n) (h : Split n) : n ≡ 1 [ZMOD 3] := by
  lift n to ℕ using hn.le
  exact split_mod_one_nat n h

namespace Params

variable (p : Params n k C D U)

theorem v_pos : 0 < p.v := by
  have h := p.seed.chart.bounds.2.2
  rw [p.prod_eq] at h
  exact pos_of_mul_pos_right h (by linarith [p.parts.large p.seed])

theorem v_residue : scaleTwo n ^ 3*p.v ≡ 1 [ZMOD 3] := by
  have h₁ := mul_pos (pow_pos (scale_pos n) 2) p.seed.data.dpos
  rw [p.seed.chart.d] at h₁
  have h₂ := split_mod_one (show 0 < k^3-n by linarith only [h₁]) p.seed.chart.split
  have e : (k^3-n)^2 ≡ scaleTwo n ^ 3*p.v [ZMOD 3] := by
    rw [p.parts.second]
    exact Int.modEq_iff_dvd.mpr ⟨30*k^3*n-3*n^2,by unfold Atwo; ring⟩
  exact e.symm.trans (by simpa using h₂.pow 2)

theorem even_of_split (h : Split p.v) : n%2 = 0 := by
  by_contra hn
  have e := p.v_residue
  rw [show scaleTwo n=2 from if_neg hn] at e
  have h₁ := split_mod_one p.v_pos h
  have h₂ : (2:ℤ)^3*1 ≡ 1 [ZMOD 3] := (h₁.mul_left (2^3)).symm.trans e
  exact absurd h₂ (by decide)

theorem split_of_primitive (w : Row n C D r Y d M V U) (h : IsCoprime p.v r) : Split p.v := by
  obtain ⟨_,_,hv,_⟩ := p.local_iff.mp ⟨Y,d,M,V,w⟩
  exact p.split_of_root (dvd_refl _) (h.dvd_of_dvd_mul_left hv)

theorem primitive_iff :
    (∃ r Y d : ℤ, ∃ V : Eis, Row n C D r Y d 1 V U ∧ IsCoprime (A n C D) r) ↔ Split p.v := by
  constructor
  · rintro ⟨r,Y,d,V,w,h⟩
    rw [p.prod_eq] at h
    exact p.split_of_primitive w h.of_mul_left_right
  intro hs
  obtain ⟨x,hx⟩ := (p.parts.branch p.seed).root
  obtain ⟨y,hy⟩ := (p.lift_iff (dvd_refl _)).mpr hs
  obtain ⟨z,hz⟩ := p.seed.data.root
  obtain ⟨t,hx',hy'⟩ := NormLift.crt ((p.parts.coprime p.seed).pow_right (n:=2)) x y
  have cp := p.seed.data.coprime_A
  rw [p.prod_eq] at cp
  obtain ⟨r,hr,ht⟩ := NormLift.crt
    (cp.of_mul_right_left.mul_right (cp.of_mul_right_right.pow_right (n:=2))) z t
  have eu := hx'.trans (ht.of_dvd (dvd_mul_right ..))
  have ev := hy'.trans (ht.of_dvd (dvd_mul_left ..))
  have hd := (((hr.pow 2).mul_left 3).add_left C).dvd_iff.mp hz
  have hu := ((eu.pow 2).add_left C).dvd_iff.mp hx
  have hl : p.v^2 ∣ p.liftTerm r :=
    (((ev.pow 2).add_left C).mul_left (2*p.l*p.H) |>.sub_left (p.q*(p.u*p.v))).dvd_iff.mp hy
  have hv := p.liftTerm_root (dvd_refl _) hl
  have ha : A n C D ∣ C+r^2 := by rw [p.prod_eq]; exact (p.parts.coprime p.seed).mul_dvd hu hv
  have he : -C ≡ r^2 [ZMOD A n C D] := Int.modEq_iff_dvd.mpr (by rw [sub_neg_eq_add,add_comm]; exact ha)
  rw [sq r] at he
  have hc := (cop_mod p.seed.coprime_C_A.symm.neg_right he).of_mul_right_left
  have w := (p.local_iff (r:=r)).mpr ⟨hd,dvd_mul_of_dvd_right hu _,dvd_mul_of_dvd_right hv _,
    dvd_mul_of_dvd_right hl _⟩
  obtain ⟨_,j,z',hj,hz'⟩ := p.integral_iff.mp w
  obtain ⟨l,hl⟩ := p.third_exists hj hz'
  have dv : A n C D ∣ r*B n C D r := ⟨_,p.tilt_eq hj⟩
  obtain ⟨Y,hY⟩ := base_select p.seed.data hd dv
  obtain ⟨d,hd'⟩ := factor_select p.seed.data hd dv
  exact ⟨r,Y,d,p.pair j z' l,row_of_equations p.seed.data hY (by simpa using hd')
    (p.pair_eq hj hz' hl),hc⟩

theorem odd_obstruction (hn : n%2 ≠ 0) (w : Row n C D r Y d M V U) : ¬ IsCoprime p.v r :=
  fun h => hn (p.even_of_split (p.split_of_primitive w h))

#print axioms split_mod_one
#print axioms v_residue
#print axioms even_of_split
#print axioms primitive_iff
#print axioms odd_obstruction

end Params
end ThreeCubesResearch.CubicBalance.SkewAlgebra

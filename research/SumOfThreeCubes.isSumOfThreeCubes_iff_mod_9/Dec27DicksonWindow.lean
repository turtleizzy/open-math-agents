import Dec27DicksonLead
import Dec27MxPrimitive
import Dec27MxChoice

/-! Cube-root moduli prescribed in both a finite class and a real interval. -/

namespace ThreeCubesResearch.Dickson
open Filter GUCone.Approx
variable {n m H x y a : ℤ}

def Root (n m : ℤ) : Prop := ∃ z : ℤ, z^3 ≡ n [ZMOD m]

theorem Root.mul (hx : Root n x) (hy : Root n y) (c : IsCoprime x y) :
    Root n (x*y) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨z,zx,zy⟩ := crt c u v
  exact ⟨z,Int.modEq_iff_dvd.mpr <|
    c.mul_dvd ((zx.pow 3).trans hu).dvd ((zy.pow 3).trans hv).dvd⟩

theorem Root.neg (hx : Root n x) : Root n (-x) := by
  obtain ⟨z,hz⟩ := hx
  exact ⟨z,hz.of_dvd (by simp)⟩

theorem lift_unit (c : IsCoprime m a) (nz : H≠0) :
    ∃ b : ℤ, IsCoprime (m*H) b ∧ b ≡ a [ZMOD m] := by
  obtain ⟨u,v,e,s,cv⟩ := part m nz
  obtain ⟨b,hb,hv⟩ := crt cv a 1
  have cb := coprime_mod hb c
  rw [e]
  exact ⟨b,cb.mul_left ((s cb).mul_left (coprime_mod hv ⟨0,1,by ring⟩)),hb⟩

theorem root_progression (n : ℤ) (nm : m≠0) (m3 : 3∣m) (c : IsCoprime m a) :
    ∃ q d w : ℤ, 0<q*d^3 ∧ ∀ i : ℕ,
      q*((d*i+w)^3-n) ≡ a [ZMOD m] ∧ Root n (q*((d*i+w)^3-n)) := by
  obtain ⟨z,cz⟩ := Fixed.seed n nm
  obtain ⟨b,cb,hb⟩ := unit_res cz c
  obtain ⟨q,hq,gq,eq⟩ := signed_prime nm m3 cb m
  have cc := (hq.coprime nm gq).symm
  obtain ⟨v,cv⟩ := Fixed.seed n hq.ne
  obtain ⟨w,wz,wv⟩ := crt cc z v
  let d := m^2*q
  have qd : 0<q*d^3 := by
    rw [show q*d^3=(m^3*q^2)^2 by unfold d;ring]
    exact sq_pos_of_ne_zero (mul_ne_zero (pow_ne_zero 3 nm) (pow_ne_zero 2 hq.ne))
  refine ⟨q,d,w,qd,fun i => ?_⟩
  have f : d*i+w ≡ w [ZMOD m*q] :=
    Int.modEq_iff_dvd.mpr ⟨-m*i,by unfold d;ring⟩
  have g := (((f.of_dvd (dvd_mul_right m q)).trans wz).pow 3).sub_right n
  have j := (((f.of_dvd (dvd_mul_left q m)).trans wv).pow 3).sub_right n
  refine ⟨by rw [mul_comm]; exact (g.mul eq).trans hb,?_⟩
  have r : Root n ((d*i+w)^3-n) :=
    ⟨d*i+w,Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩⟩
  exact Root.mul (hq.cube n) r (coprime_mod j cv)

private theorem prog_lead (d w n q : ℤ) :
    Lead 3 (fun i => q*((d*i+w)^3-n)) (q*d^3) := by
  simpa using ((((Lead.linear d w).pow 3).sub (Lead.small n (by decide : 1*3≠0))).scale q)

theorem window_one (n : ℤ) (nm : m≠0) (m3 : 3∣m) (c : IsCoprime m a)
    {L U : ℝ} (hl : 0<L) (hu : L<U) :
    ∀ᶠ p : ℕ in atTop, ∃ r : ℤ,
       L*p < (r:ℝ) ∧ (r:ℝ)<U*p ∧ Root n r ∧ r ≡ a [ZMOD m] := by
  obtain ⟨q,d,w,h,all⟩ := root_progression n nm m3 c
  have j : Lead 3 (fun i : ℕ => q*((d*(↑(i+1):ℤ)+w)^3-n)) (q*d^3) := by
    simpa [mul_add,add_assoc,add_comm d w] using prog_lead d (w+d) n q
  filter_upwards [(prog_lead d w n q).window j h (by decide) hl hu] with p hp
  obtain ⟨i,h₁,h₂⟩ := hp
  exact ⟨_,h₁,h₂,(all i).2,(all i).1⟩

theorem window_all (n : ℤ) (nm : m≠0) (m3 : 3∣m) (nh : H≠0)
    {L U : ℝ} (hl : 0<L) (hu : L<U) :
    ∀ᶠ p : ℕ in atTop, ∀ a : ℤ, IsCoprime m a → ∃ r : ℤ,
       L*p < (r:ℝ) ∧ (r:ℝ)<U*p ∧ Root n r ∧ r ≡ a [ZMOD m] ∧ IsCoprime H r := by
  let I := Set.Ico (0:ℤ) |m|
  have ev : ∀ᶠ p : ℕ in atTop, ∀ a ∈ I, IsCoprime m a → ∃ r : ℤ,
       L*p < (r:ℝ) ∧ (r:ℝ)<U*p ∧ Root n r ∧ r ≡ a [ZMOD m] ∧ IsCoprime H r := by
    refine (eventually_all_finite (Set.finite_Ico ..)).mpr ?_
    intro a _
    by_cases c : IsCoprime m a
    · obtain ⟨b,cb,hb⟩ := lift_unit c nh
      filter_upwards [window_one n (mul_ne_zero nm nh) (dvd_mul_of_dvd_left m3 H) cb hl hu]
        with p hp
      obtain ⟨r,lr,ur,rt,e⟩ := hp
      exact fun _ => ⟨r,lr,ur,rt,(e.of_dvd (dvd_mul_right _ _)).trans hb,
        (coprime_mod e cb).of_mul_left_right⟩
    exact Eventually.of_forall fun _ h => (c h).elim
  filter_upwards [ev] with p hp
  intro a ca
  have ha : a % m ∈ I := ⟨Int.emod_nonneg a nm,Int.emod_lt_abs a nm⟩
  have e : a % m ≡ a [ZMOD m] := Int.emod_emod _ _
  obtain ⟨r,lr,ur,rt,er,cr⟩ := hp _ ha (coprime_mod e ca)
  exact ⟨r,lr,ur,rt,er.trans e,cr⟩

#print axioms window_all
end ThreeCubesResearch.Dickson

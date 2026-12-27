import Dec27MxRealize

/-! Exact equivalence at a nondegenerate fixed frame between local
simultaneous points and the existence of global matrix families. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed
open Dec26GCMatrix Matrix

def Reachable (n k : ℤ) : Prop :=
  ∀ m : ℤ, m≠0 → ∃ X Y Z : ℤ, Family n m 1 X Y Z k

variable {n k m X Y Z t : ℤ} {U : Mat}

theorem lift (hm : 1 < m) (nk : k≠0) (na : n+3*k≠0)
    (h3 : 3∣m) (hk : k∣m) (ha : n+3*k∣m)
    (h : Near n k ((scale n k (k*m))^3) X Y Z) :
    Family n m 1 X Y Z k := by
  have dm : m∣k*m := dvd_mul_left _ _
  obtain ⟨s⟩ := ready (mul_ne_zero nk (by omega)) nk na
    (h3.trans dm) (dvd_mul_right _ _) (ha.trans dm) h
  have d : k*m∣(scale n k (k*m))^3 := by
    unfold scale
    exact dvd_pow (((dvd_mul_left _ _).trans (dvd_mul_left _ _)).trans (dvd_mul_left _ _))
      (by decide)
  obtain ⟨A,u,na,sa,cu,eh,da⟩ := factor hm nk (h.2.of_dvd d)
  exact s.realize hm na sa cu eh (mul_dvd_mul_right da m)
    ((support_factor hk).mul (support_self _))

theorem reach (nk : k≠0) (na : n+3*k≠0) (o : All n k) : Reachable n k := by
  intro l hl
  let m := 3* |k*(n+3*k)*l|
  have hy := abs_pos.mpr (mul_ne_zero (mul_ne_zero nk na) hl)
  have hm : 1 < m := by unfold m;omega
  have hd : k*(n+3*k)*l∣m :=
    dvd_mul_of_dvd_right ((dvd_abs _ _).mpr (dvd_refl _)) _
  have dl := (dvd_mul_left _ _).trans hd
  have dk := ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans hd
  have da := ((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans hd
  have ns : scale n k (k*m)≠0 := by
    unfold scale
    exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 na))
      (mul_ne_zero (by decide) (mul_ne_zero nk (mul_ne_zero nk (by omega))))
  obtain ⟨X,Y,Z,h⟩ := o _ (pow_ne_zero 3 ns)
  have r := lift hm nk na (dvd_mul_right _ _) dk da h
  refine ⟨X,Y,Z,?_⟩
  intro B
  obtain ⟨t,U,h1,h2,h3,h4,h5⟩ := r B
  exact ⟨t,U,h1,h2,fun i j => (h3 i j).of_dvd dl,(pow_dvd_pow_of_dvd dl 2).trans h4,h5⟩

theorem match_near (o : test n t U) (f : (frame U).det= -k) (h : Match m 1 X Y Z U) :
    Near n k m X Y Z := by
  let V := M X Y Z
  have e (i j : Fin 3) : (U i j : ZMod m.natAbs) = V i j := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    simpa only [one_mul] using (h i j).of_dvd (show (m.natAbs:ℤ)∣m by simp)
  have d (a b : ℤ) (h : (a : ZMod m.natAbs)=b) : a≡b [ZMOD m] :=
    ((ZMod.intCast_eq_intCast_iff _ _ _).mp h).of_dvd (by simp)
  constructor
  · rw [←determinant,←o.1]
    change V.det ≡ U.det [ZMOD m]
    apply d
    simp only [det_fin_three,Int.cast_sub,Int.cast_mul,Int.cast_add,e]
  rw [show K X Y Z= -(frame V).det by unfold K V;rw [at_triple];ring,←neg_eq_iff_eq_neg.mpr f]
  apply d
  simp [frame,det_fin_three,mul_apply,Fin.sum_univ_three,e]

theorem iff_reachable (nk : k≠0) (na : n+3*k≠0) : All n k ↔ Reachable n k := by
  refine ⟨reach nk na,?_⟩
  intro o m hm
  obtain ⟨X,Y,Z,h⟩ := o m hm
  obtain ⟨t,U,h1,h2,h3,_⟩ := h 0
  exact ⟨X,Y,Z,match_near h1 h2 h3⟩

#print axioms iff_reachable
end ThreeCubesResearch.GUCone.Approx.Fixed

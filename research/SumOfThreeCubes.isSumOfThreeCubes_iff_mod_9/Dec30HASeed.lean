import Dec30HASupported

/-! The interpolation from UniformSeedCenter with the strengthened choice of parameter from rich_supported. -/
namespace ThreeCubesResearch.HA

open CubicPath TangentLifts UniformProjection UniformFirstPath UniformEndpoints UniformRichmond UniformPrimeProgressions
open UniformFiberBezout UniformAssembly
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

private theorem pair_nonzero (P : Point ℤ) (d : ∀ i j : Fin 3, i≠j → P i.castSucc^2≠P j.castSucc^2) (i : Fin 3) :
    pair i P≠0 := by
  have h01 := d 0 1 (by decide)
  have h02 := d 0 2 (by decide)
  have h12 := d 1 2 (by decide)
  change P 0^2≠P 1^2 at h01
  change P 0^2≠P 2^2 at h02
  change P 1^2≠P 2^2 at h12
  fin_cases i
  · change P 1+P 2≠0
    exact fun z => h12 (by linear_combination (P 1-P 2)*z)
  · change P 0+P 2≠0
    exact fun z => h02 (by linear_combination (P 0-P 2)*z)
  · change P 0+P 1≠0
    exact fun z => h01 (by linear_combination (P 0-P 1)*z)

theorem rich_seed {n e : ℤ} (D : SeedData n e) (hn : n≠0) {M : ℕ} (hM : M≠0)
    (he : IsCoprime (6*(M:ℤ)) e) (base : ∀ x : ℂ, ∃ i, first D.j x i≠0) :
    ∀ L, RichCenter n M L := by
  intro L
  let j := D.j
  let E := actual n j D.v
  let i := axis j
  let o := omitZero j
  let m := other o
  have rightD : D.b*D.Y 3=pair m E*E 3 := by
    have h := congrFun D.right_factor 3
    simpa only [scale,reflD] using h
  have hE : pair m E*E 3≠0 := rightD ▸ mul_ne_zero D.b_ne D.Y_ne
  obtain ⟨q,hq,avoid⟩ := choose_avoidance D.d D.k (initialScale j) (pair m E*E 3) i o D.k_ne hE
  obtain ⟨s,h9,het,loc⟩ := choose D hM he q hq
  let R := B j D.d D.k s
  let Q := X j D.l D.d D.k s
  let f := firstFactor j D.a D.d D.k s
  let z := secondFactor D.b s
  let T := badSupport D.special D.k s
  have shape := avoid s het
  change (∀ u : Fin 3, R u.castSucc≠0) ∧ (∀ u v : Fin 3, u≠v → R u.castSucc^2≠R v.castSucc^2) ∧
    -(initialScale j)^2*pair i R*R 3≠s^18*(pair m E*E 3) at shape
  have get := loc 2 Nat.prime_two (by decide) (control_dvd D M 2 (Or.inl (dvd_mul_of_dvd_left (by decide : 2∣6) M)))
  have sn : s≠0 := fun h => get.1 (by simp [h])
  have hnrm : H D.k s≠0 := by
    intro h
    have red := congrArg (Int.castRingHom (ZMod 2)) h
    exact get.2.1 (by simpa [H] using red)
  have den : R 3≠0 := by rw [show R 3=D.d*s^2*H D.k s from BD ..]; exact mul_ne_zero (mul_ne_zero D.d_ne (pow_ne_zero _ sn)) hnrm
  have pr : pair i R≠0 := pair_nonzero _ shape.2.1 i
  obtain ⟨F,hF,h0,h1,geom⟩ := UniformActualCurve.exists_path j hn D.d_ne sn D.v_ne D.identity base
    (mul_ne_zero_iff.mp hE).2 den pr (mul_ne_zero_iff.mp hE).1
  have f0 (t : Fin 4) : (F t).eval 0=f*Q t := by
    have h := congrFun h0 t
    change (F t).eval 0=(-(initialScale j)^2*pair i R)*UniformEndpoints.refl i R t at h
    rw [←D.left_factor] at h
    change (F t).eval 0=(D.a*pair i R)*(D.l*UniformEndpoints.refl i R t)
    rw [h]; ring
  have f1 (t : Fin 4) : (F t).eval 1=z*D.Y t := by
    have h := congrFun h1 t
    have u := congrFun D.right_factor t
    change D.b*D.Y t=pair m E*UniformEndpoints.refl m E t at u
    change (F t).eval 1=(s^18*pair m E)*UniformEndpoints.refl m E t at h
    change (F t).eval 1=(D.b*s^18)*D.Y t
    rw [h]
    linear_combination -s^18*u
  have diff : (F 3).eval 0≠(F 3).eval 1 := by
    have a := congrFun h0 3
    have b := congrFun h1 3
    change (F 3).eval 0=(-(initialScale j)^2*pair i R)*UniformEndpoints.refl i R 3 at a
    change (F 3).eval 1=(s^18*pair m E)*UniformEndpoints.refl m E 3 at b
    rw [reflD] at a b
    rw [a,b,mul_assoc (s^18)]
    exact shape.2.2
  have pp := primes D M s h9 loc
  exact rich_supported (T:=T) hM F Q D.Y (mul_ne_zero D.a_ne pr) (mul_ne_zero D.b_ne (pow_ne_zero _ sn))
    hF f0 f1 diff geom (fun p hp => (pp p hp).first) (fun p hp => (pp p hp).second)
    (fun p hp => (pp p hp).leftD) (fun p hp => (pp p hp).rightD) L

theorem rich_centers {n : ℤ} (nz : n ≠ 0) (ok : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    {m : ℕ} (hm : m≠0) (L : ℕ) : RichCenter n m L := by
  have h3 : ¬(3:ℤ)∣1 := by decide
  have seed : Nonempty (SeedData n 1) := by
    by_cases h : (9:ℤ)∣n
    · exact seed_of_nine nz h h3
    have a4 : n%9≠4 := fun eq => ok (Or.inl (show n≡4 [ZMOD 9] from eq))
    have a5 : n%9≠5 := fun eq => ok (Or.inr (show n≡5 [ZMOD 9] from eq))
    obtain ⟨D⟩ := ThreeAdicEndpointTransfer.select ⟨a4,a5⟩ h h3
    exact seed_of_selected nz D
  obtain ⟨D⟩ := seed
  exact rich_seed D nz hm ⟨0,1,by ring⟩ (first_base_free D.j) L

#print axioms rich_seed
#print axioms rich_centers

end
end ThreeCubesResearch.HA

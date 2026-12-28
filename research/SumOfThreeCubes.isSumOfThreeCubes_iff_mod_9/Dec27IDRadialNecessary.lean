import Dec27IDRadialPlaneEquality

/-! If the chain reaches an integral point in the difference pencil,
every intermediate Pell denominator squared is supported by the level
and the first tangent denominator. -/
namespace ThreeCubesResearch.ID.Radial
open CubicPath

variable {p : ℕ} [Fact p.Prime] {n r s : ℤ}

private theorem mul_power {a b : ℤ} (h : ∀ t : ℕ, (p:ℤ)^t∣a ↔ (p:ℤ)^t∣b)
    (t : ℕ) (m : ℤ) (ha : (p:ℤ)^t∣m*a) : (p:ℤ)^t∣m*b := by
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  induction t generalizing m with
  | zero => simp
  | succ t ih =>
    by_cases hm : (p:ℤ)∣m
    · obtain ⟨u,hu⟩ := hm
      rw [hu,mul_assoc,pow_succ'] at ha ⊢
      exact mul_dvd_mul_left _ (ih u ((mul_dvd_mul_iff_left pr.ne_zero).mp ha))
    · have hc : IsCoprime ((p:ℤ)^(t+1)) m := (pr.coprime_iff_not_dvd.mpr hm).pow_left
      exact dvd_mul_of_dvd_right ((h _).mp (hc.dvd_of_dvd_mul_left ha)) _

theorem Chain.window (R : Chain n)
    (h2 : ¬ (p:ℤ)∣2) (hn : ¬ (p:ℤ)^3∣n) (hrs : IsCoprime r s)
    (hπ : ∀ j, Plane.In r s (R.P j)) (hp : ∀ j, Primitive p (R.P j))
    {a b : ℕ} (hab : a≤b)
    (hl : ∀ j, a≤j → j<b → ¬ (p:ℤ)∣R.rates.l j) (t : ℕ) :
    (p:ℤ)^t∣R.P a 3 ↔ (p:ℤ)^t∣R.P b 3 := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    obtain ⟨ha,hb,ht,hr⟩ := R.data j
    refine (ih (fun z hz hz' => hl z hz (by omega))).trans ?_
    apply Plane.same (u:=R.rates.l j) (v:=R.rates.m j) h2 hn hrs
      (hl j hj (by omega)) ha hb (hπ _) (hπ _) (hp _) (hp _)
    · unfold Plane.M
      unfold mix at ht
      linear_combination R.rates.l j*ht
    · unfold Plane.M
      unfold Rate mix at hr
      linear_combination hr

theorem Chain.necessary (R : Chain n)
    (h2 : ¬ (p:ℤ)∣2) (h3 : ¬ (p:ℤ)∣3) (hn : ¬ (p:ℤ)^3∣n) (hrs : IsCoprime r s)
    (hπ : ∀ j, Plane.In r s (R.P j)) (hp : ∀ j, Primitive p (R.P j))
    {i k t : ℕ} (hik : i+2 ≤ k) (hk : ¬ (p:ℤ)∣R.P k 3)
    (hd : (p:ℤ)^t∣D (R.rates.m i) (R.rates.l i)) : (p:ℤ)^(2*t)∣n*R.P 1 3 := by
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  by_cases hz : t=0
  · simp [hz]
  have hd' : (p:ℤ)^(2*t)∣R.rates.l (i+1) := by
    rw [R.rates.nl,nextL,mul_comm 2 t,pow_mul]
    exact pow_dvd_pow_of_dvd hd 2
  have hl := (dvd_pow_self (p:ℤ) (by omega : 2*t≠0)).trans hd'
  have after := R.window h2 hn hrs hπ hp hik
    (fun j hj _ => R.rates.later pr h2 h3 hl (by omega : i+1 < j)) 1
  have hc : ¬(p:ℤ)∣R.P (i+2) 3 := by simpa only [pow_one] using after.not.mpr (by simpa using hk)
  have before := R.window h2 hn hrs hπ hp (by omega : 1 ≤ i+1)
    (fun j _ hj h => R.rates.later pr h2 h3 h hj hl)
  have hm : ¬ (p:ℤ)∣R.rates.m (i+1)-R.rates.l (i+1) := by
    intro h
    exact R.rates.good pr h2 h3 _ ⟨by simpa using dvd_add h hl,hl⟩
  have hy : IsCoprime ((p:ℤ)^(2*t)) ((R.rates.m (i+1)-R.rates.l (i+1))*R.P (i+2) 3^2) :=
    ((pr.coprime_iff_not_dvd.mpr hm).mul_right (pr.coprime_iff_not_dvd.mpr hc).pow_right).pow_left
  apply mul_power (fun t => (before t).symm) (2*t) n
  apply hy.dvd_of_dvd_mul_right
  have hr := (R.data (i+1)).2.2.2
  unfold Rate at hr
  convert dvd_mul_of_dvd_left hd' (mix n (R.P (i+2)) (R.P (i+1))) using 1
  rw [hr]
  ring

#print axioms Chain.window
#print axioms Chain.necessary

end ThreeCubesResearch.ID.Radial

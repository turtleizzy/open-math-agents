import Dec27IDRadialPlaneLift

/-! In the pencil r(x−y)=s z, the denominator-exponent argument applies
even at the prime divisors of a cube-free level, away from two. -/
namespace ThreeCubesResearch.ID.Radial.Plane
open CubicPath

variable {p : ℕ} [Fact p.Prime] {n l r s u v : ℤ} {X Y : Point ℤ}

private theorem rule {t : ℕ} {A B : ℤ} {W : Point ℤ}
    (hn : ¬ (p:ℤ)^3∣n) (h : l*C W=n*((p:ℤ)^t)^3*(A+(p:ℤ)*B))
    (h0 : (p:ℤ)*(p:ℤ)^t∣W 0) (h1 : (p:ℤ)*(p:ℤ)^t∣W 1) (h2 : (p:ℤ)*(p:ℤ)^t∣W 2) :
    (p:ℤ)∣A := by
  obtain ⟨a,ha⟩ := h0
  obtain ⟨b,hb⟩ := h1
  obtain ⟨c,hc⟩ := h2
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have dv : (p:ℤ)^3∣n*(A+(p:ℤ)*B) := by
    refine ⟨l*(a^3+b^3+c^3),mul_left_cancel₀ (pow_ne_zero 3 (pow_ne_zero t pr.ne_zero)) ?_⟩
    unfold C at h
    rw [ha,hb,hc] at h
    linear_combination -h
  by_contra hA
  have ht : ¬ (p:ℤ)∣A+(p:ℤ)*B := fun d => hA ((dvd_add_left (dvd_mul_right _ _)).mp d)
  exact hn ((pr.coprime_iff_not_dvd.mpr ht).pow_left.dvd_of_dvd_mul_right dv)

theorem next_power (h2 : ¬ (p:ℤ)∣2) (hn : ¬ (p:ℤ)^3∣n) (hrs : IsCoprime r s)
    (hl : ¬ (p:ℤ)∣l) (hx : On n X) (hy : On n Y)
    (hr : In r s X) (hs : In r s Y) (hp : Primitive p X)
    (hu : l*M X Y=n*X 3^2*Y 3*u) (hv : l*M Y X=n*Y 3^2*X 3*v)
    (t : ℕ) (hd : (p:ℤ)*(p:ℤ)^t ∣ X 3) (he : (p:ℤ)^t∣Y 3) :
    (p:ℤ)*(p:ℤ)^t ∣ Y 3 := by
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  obtain ⟨i,hi⟩ := hp
  have hd0 : (p:ℤ)∣X 3 := (dvd_mul_right ..).trans hd
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := he
  let W : Point ℤ := fun j => X i*Y j-Y i*X j
  have hw : W i=0 := by unfold W; ring
  have hw' : In r s W := by
    unfold In at hr hs ⊢
    unfold W
    linear_combination X i*hs-Y i*hr
  have hm : (p:ℤ)*(p:ℤ)^t ∣ l*M X W := by
    refine ⟨n*((p:ℤ)^t)^2*(p:ℤ)*a^2*(X i*b*u-Y i*p*a*l),?_⟩
    have hu' := hu
    have hx' := hx
    unfold On at hx'
    unfold M at hu' ⊢
    unfold W
    rw [ha,hb] at hu'
    rw [ha] at hx'
    linear_combination X i*hu'-l*Y i*hx'
  have hm' : (p:ℤ)*((p:ℤ)^t)^2 ∣ l*M W X := by
    refine ⟨n*((p:ℤ)^t)*(X i^2*b^2*a*v-2*X i*Y i*p*a^2*b*u+Y i^2*(p:ℤ)^2*a^3*l),?_⟩
    have hu' := hu
    have hv' := hv
    have hx' := hx
    unfold On at hx'
    unfold M at hu' hv' ⊢
    unfold W
    rw [ha,hb] at hu' hv'
    rw [ha] at hx'
    linear_combination X i^2*hv'-2*X i*Y i*hu'+l*Y i^2*hx'
  obtain ⟨e0,e1,e2⟩ := lift h2 hrs hl hx hd0 hr hw' hi hw t hm hm'
  have hf : l*C W=n*((p:ℤ)^t)^3*(X i^3*b^3*l+(p:ℤ)*
      (-3*X i^2*Y i*b^2*a*v+3*X i*Y i^2*p*a^2*b*u-Y i^3*(p:ℤ)^2*a^3*l)) := by
    unfold On at hx hy
    unfold M at hu hv
    unfold C W
    rw [ha,hb] at hu hv
    rw [ha] at hx
    rw [hb] at hy
    linear_combination l*X i^3*hy-l*Y i^3*hx-3*X i^2*Y i*hv+3*X i*Y i^2*hu
  have bp := rule hn hf e0 e1 e2
  have bp' := (pr.dvd_mul.mp bp).resolve_right hl
  have no : ¬(p:ℤ)∣X i^3 := fun d => hi (pr.dvd_of_dvd_pow d)
  have bp'' := pr.dvd_of_dvd_pow ((pr.dvd_mul.mp bp').resolve_left no)
  obtain ⟨k,hk⟩ := bp''
  exact ⟨k,by rw [hb,hk];ring⟩

theorem same (h2 : ¬ (p:ℤ)∣2) (hn : ¬ (p:ℤ)^3∣n) (hrs : IsCoprime r s)
    (hl : ¬ (p:ℤ)∣l) (hx : On n X) (hy : On n Y)
    (hr : In r s X) (hs : In r s Y) (hp : Primitive p X) (hp' : Primitive p Y)
    (hu : l*M X Y=n*X 3^2*Y 3*u) (hv : l*M Y X=n*Y 3^2*X 3*v)
    (t : ℕ) : (p:ℤ)^t∣X 3 ↔ (p:ℤ)^t∣Y 3 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ']
    exact ⟨fun h => next_power h2 hn hrs hl hx hy hr hs hp hu hv t h
        (ih.mp ((dvd_mul_left ..).trans h)),
      fun h => next_power h2 hn hrs hl hy hx hs hr hp' hv hu t h
        (ih.mpr ((dvd_mul_left ..).trans h))⟩

#print axioms next_power
#print axioms same

end ThreeCubesResearch.ID.Radial.Plane

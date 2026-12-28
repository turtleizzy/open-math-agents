import Dec27IDRadialLift

/-! Equality of the two denominator exponents whenever both affine mixed
polar forms are integral at a prime where the level is a noncube. -/
namespace ThreeCubesResearch.ID.Radial
open CubicPath

variable {p : ℕ} [Fact p.Prime] {n l : ℤ} {X Y : Point ℤ}

def Primitive (p : ℕ) (X : Point ℤ) : Prop := ∃ i, ¬ (p:ℤ)∣X i

def Mixed (n l : ℤ) (X Y : Point ℤ) : Prop :=
  X 3^2*Y 3 ∣ l*mix n X Y

theorem next_power (hn : ¬ ∃ t : ZMod p, (n:ZMod p)=t^3) (hl : ¬ (p:ℤ)∣l)
    (hx : On n X) (hy : On n Y) (hp : Primitive p X)
    (hxy : Mixed n l X Y) (hyx : Mixed n l Y X)
    (r : ℕ) (hd : (p:ℤ)*(p:ℤ)^r ∣ X 3) (he : (p:ℤ)^r∣Y 3) :
    (p:ℤ)*(p:ℤ)^r ∣ Y 3 := by
  obtain ⟨i,hi⟩ := hp
  have hd0 : (p:ℤ)∣X 3 := (dvd_mul_right ..).trans hd
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := he
  obtain ⟨c,hc⟩ := hxy
  obtain ⟨d,dh⟩ := hyx
  have hc' : l*mix n X Y = (p:ℤ)*((p:ℤ)^r)^3*(p*a^2*b*c) := by
    rw [hc,ha,hb]
    ring
  have dh' : l*mix n Y X = (p:ℤ)*((p:ℤ)^r)^3*(b^2*a*d) := by
    rw [dh,ha,hb]
    ring
  let W : Point ℤ := fun j => X i*Y j-Y i*X j
  have hw : W i=0 := by unfold W; ring
  have h0 : (p:ℤ)*((p:ℤ)^r)^3 ∣ l*F n W := by
    refine ⟨-3*X i^2*Y i*(b^2*a*d)+3*X i*Y i^2*(p*a^2*b*c),?_⟩
    unfold On at hx hy
    unfold mix at hc' dh'
    unfold F W
    linear_combination l*X i^3*hy-l*Y i^3*hx-3*X i^2*Y i*dh'+3*X i*Y i^2*hc'
  have h1 : (p:ℤ)*(p:ℤ)^r ∣ l*mix n X W := by
    refine ⟨((p:ℤ)^r)^2*X i*(p*a^2*b*c),?_⟩
    unfold On at hx
    unfold mix at hc' ⊢
    unfold W
    linear_combination X i*hc'-l*Y i*hx
  have h2 : (p:ℤ)*((p:ℤ)^r)^2 ∣ l*mix n W X := by
    refine ⟨(p:ℤ)^r*(X i^2*(b^2*a*d)-2*X i*Y i*(p*a^2*b*c)),?_⟩
    unfold On at hx
    unfold mix at hc' dh' ⊢
    unfold W
    linear_combination X i^2*dh'-2*X i*Y i*hc'+l*Y i^2*hx
  have ht := lift hn hl hx hd0 hi r hw h0 h1 h2 3
  obtain ⟨e,he⟩ := ht
  have hp : (p:ℤ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : X i*b=(p:ℤ)*(e+Y i*a) := by
    refine mul_left_cancel₀ (pow_ne_zero r hp) ?_
    change X i*Y 3-Y i*X 3=_ at he
    rw [ha,hb] at he
    linear_combination he
  have bp : (p:ℤ)∣b := by
    have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    exact (pr.dvd_mul.mp ⟨_,key⟩).resolve_left hi
  obtain ⟨u,hu⟩ := bp
  refine ⟨u,?_⟩
  rw [hb,hu]
  ring

theorem same_power (hn : ¬ ∃ t : ZMod p, (n:ZMod p)=t^3) (hl : ¬ (p:ℤ)∣l)
    (hx : On n X) (hy : On n Y) (hp : Primitive p X) (hp' : Primitive p Y)
    (hxy : Mixed n l X Y) (hyx : Mixed n l Y X) (r : ℕ) :
    (p:ℤ)^r ∣ X 3 ↔ (p:ℤ)^r ∣ Y 3 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ']
    exact ⟨fun h => next_power hn hl hx hy hp hxy hyx r h
        (ih.mp ((dvd_mul_left ..).trans h)),
      fun h => next_power hn hl hy hx hp' hyx hxy r h
        (ih.mpr ((dvd_mul_left ..).trans h))⟩

#print axioms next_power
#print axioms same_power

end ThreeCubesResearch.ID.Radial

import Dec27IDRadialPlane

/-! Lift the vanishing of the three spatial coordinates over a prime power. -/
namespace ThreeCubesResearch.ID.Radial.Plane
open CubicPath

variable {p : ℕ} [Fact p.Prime] {n l r s : ℤ} {X W : Point ℤ}

private theorem first (h2 : ¬(p:ℤ)∣2) (hrs : IsCoprime r s)
    (hl : ¬ (p:ℤ)∣l) (hx : On n X) (hd : (p:ℤ)∣X 3)
    (hr : In r s X) (hs : In r s W)
    {i : Fin 4} (hi : ¬ (p:ℤ)∣X i) (hw : W i=0)
    (h1 : (p:ℤ)∣l*M X W) (h2' : (p:ℤ)∣l*M W X) :
    (p:ℤ)∣W 0 ∧ (p:ℤ)∣W 1 ∧ (p:ℤ)∣W 2 := by
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have h2z : (2:ZMod p)≠0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (2:ℤ) p).not.mpr h2
  have hnz : (r:ZMod p)≠0 ∨ (s:ZMod p)≠0 := by
    obtain ⟨a,b,h⟩ := hrs
    have hu := congrArg (fun z : ℤ => (z:ZMod p)) h
    push_cast at hu
    by_contra! hz
    simp [hz] at hu
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd
  have a := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ((pr.dvd_mul.mp h1).resolve_left hl)
  have b := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ((pr.dvd_mul.mp h2').resolve_left hl)
  have c := congrArg (fun z : ℤ => (z:ZMod p)) hx
  have d := congrArg (fun z : ℤ => (z:ZMod p)) hr
  have f := congrArg (fun z : ℤ => (z:ZMod p)) hs
  unfold M at a b
  push_cast at a b c d f
  have h := clear (X:=fun j => (X j:ZMod p)) (W:=fun j => (W j:ZMod p))
    (i:=i) h2z hnz (by simpa [C,e] using c) d f a b
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mpr hi) (by simp [hw]) e
  simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd] using h

theorem lift (h2 : ¬(p:ℤ)∣2) (hrs : IsCoprime r s)
    (hl : ¬ (p:ℤ)∣l) (hx : On n X) (hd : (p:ℤ)∣X 3)
    (hr : In r s X) (hs : In r s W)
    {i : Fin 4} (hi : ¬ (p:ℤ)∣X i) (hw : W i=0)
    (t : ℕ) (h1 : (p:ℤ)*(p:ℤ)^t ∣ l*M X W)
    (h2' : (p:ℤ)*((p:ℤ)^t)^2 ∣ l*M W X) :
    (p:ℤ)*(p:ℤ)^t∣W 0 ∧ (p:ℤ)*(p:ℤ)^t∣W 1 ∧ (p:ℤ)*(p:ℤ)^t∣W 2 := by
  induction t generalizing W with
  | zero =>
    simpa using first h2 hrs hl hx hd hr hs hi hw (by simpa using h1) (by simpa using h2')
  | succ t ih =>
    have hp : (p:ℤ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    obtain ⟨e0,e1,e2⟩ := first h2 hrs hl hx hd hr hs hi hw
      ((dvd_mul_right ..).trans h1) ((dvd_mul_right ..).trans h2')
    let V : Point ℤ := fun j => W j / p
    have u0 : W 0=(p:ℤ)*V 0 := (Int.mul_ediv_cancel' e0).symm
    have u1 : W 1=(p:ℤ)*V 1 := (Int.mul_ediv_cancel' e1).symm
    have u2 : W 2=(p:ℤ)*V 2 := (Int.mul_ediv_cancel' e2).symm
    have hv : V i=0 := by simp [V,hw]
    have hV : In r s V := by
      unfold In at hs ⊢
      apply mul_left_cancel₀ hp
      rw [u0,u1,u2] at hs
      linear_combination hs
    have v1 : (p:ℤ)*(p:ℤ)^t ∣ l*M X V := by
      obtain ⟨a,ha⟩ := h1
      refine ⟨a,mul_left_cancel₀ hp ?_⟩
      unfold M at ha ⊢
      rw [u0,u1,u2,pow_succ (p:ℤ) t] at ha
      linear_combination ha
    have v2 : (p:ℤ)*((p:ℤ)^t)^2 ∣ l*M V X := by
      obtain ⟨a,ha⟩ := h2'
      refine ⟨a,mul_left_cancel₀ (pow_ne_zero 2 hp) ?_⟩
      unfold M at ha ⊢
      rw [u0,u1,u2,pow_succ (p:ℤ) t] at ha
      linear_combination ha
    obtain ⟨a,b,c⟩ := ih hV hv v1 v2
    rw [u0,u1,u2,pow_succ']
    exact ⟨mul_dvd_mul_left _ a,mul_dvd_mul_left _ b,mul_dvd_mul_left _ c⟩

#print axioms lift

end ThreeCubesResearch.ID.Radial.Plane

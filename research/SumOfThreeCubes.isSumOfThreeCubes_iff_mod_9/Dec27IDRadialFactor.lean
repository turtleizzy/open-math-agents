import Dec27IDRadialChain

/-! At an initially integral noncube prime every newly appearing factor
is detected exactly by the polar denominator. -/
namespace ThreeCubesResearch.ID.Radial
open CubicPath

private theorem boundary {K : Type} [Field K] {X Y : Point K} {n : K}
    (hn : ¬ ∃ t : K, n=t^3) (hx : On n X) (hy : On n Y)
    (h0 : X 3=0) (h1 : mix n X Y=0) (h2 : mix n Y X=0)
    {i : Fin 4} (hi : X i≠0) : Y 3=0 := by
  let W : Point K := fun j => X i*Y j-Y i*X j
  have hW : On n W ∧ mix n X W=0 ∧ mix n W X=0 := by
    unfold On at hx hy ⊢
    unfold mix at h1 h2 ⊢
    unfold W
    refine ⟨?_,?_,?_⟩
    · linear_combination X i^3*hy-Y i^3*hx-3*X i^2*Y i*h2+3*X i*Y i^2*h1
    · linear_combination X i*h1-Y i*hx
    · linear_combination X i^2*h2-2*X i*Y i*h1+Y i^2*hx
  have z := zero_mark hn hx hW.1 h0 hW.2.1 hW.2.2 hi (by unfold W;ring) 3
  exact (mul_eq_zero.mp (by simpa [W,h0] using z : X i*Y 3=0)).resolve_left hi

variable {p : ℕ} [Fact p.Prime] {n m l : ℤ} {A B : Point ℤ}

theorem polar_unit (hn : ¬ ∃ t : ZMod p, (n:ZMod p)=t^3)
    (ha : On n A) (hb : On n B) (ht : mix n A B=0) (hp : Primitive p B)
    (hx : ¬(p:ℤ)∣A 3) (hy : (p:ℤ)∣B 3) : ¬(p:ℤ)∣mix n B A := by
  intro h
  obtain ⟨i,hi⟩ := hp
  have ha' := congrArg (fun t : ℤ => (t:ZMod p)) ha
  have hb' := congrArg (fun t : ℤ => (t:ZMod p)) hb
  have ht' := congrArg (fun t : ℤ => (t:ZMod p)) ht
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
  unfold mix at ht' h'
  push_cast at ha' hb' ht' h'
  apply hx
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  exact boundary (X:=fun j => (B j : ZMod p)) (Y:=fun j => (A j : ZMod p)) (i:=i)
    hn hb' ha' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hy) h' ht'
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mpr hi)

theorem fresh (hn : ¬ ∃ t : ZMod p, (n:ZMod p)=t^3)
    (ha : On n A) (hb : On n B) (ht : mix n A B=0) (hp : Primitive p B)
    (hr : Rate n m l A B) (hg : Good (p:ℤ) m l)
    (hx : ¬(p:ℤ)∣A 3) (r : ℕ) : (p:ℤ)^r∣l ↔ (p:ℤ)^r∣B 3^2 := by
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hn' : ¬ (p:ℤ)∣n := fun h => hn ⟨0,by simpa using
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h⟩
  have unit {a : ℤ} (h : ¬ (p:ℤ)∣a) : IsCoprime ((p:ℤ)^r) a :=
    (pr.coprime_iff_not_dvd.mpr h).pow_left
  unfold Rate at hr
  by_cases rz : r=0
  · simp [rz]
  have pdr : (p:ℤ)∣(p:ℤ)^r := dvd_pow_self _ rz
  constructor
  · intro hl
    have hm : ¬ (p:ℤ)∣m-l := by
      intro h
      have h' := pdr.trans hl
      exact hg ⟨by simpa using dvd_add h h',h'⟩
    apply (unit hx).dvd_of_dvd_mul_right
    apply ((unit hn').mul_right (unit hm)).dvd_of_dvd_mul_left
    rw [←mul_assoc,←hr]
    exact dvd_mul_of_dvd_left hl _
  · intro hy
    have hy' := pr.dvd_of_dvd_pow (pdr.trans hy)
    apply (unit (polar_unit hn ha hb ht hp hx hy')).dvd_of_dvd_mul_right
    rw [hr]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hy _) _

#print axioms polar_unit
#print axioms fresh

end ThreeCubesResearch.ID.Radial

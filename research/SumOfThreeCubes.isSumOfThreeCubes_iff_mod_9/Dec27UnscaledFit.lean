import Dec27UnscaledScale

/-! Interpolating the total at the prime 3 by the parameter of the sextic. -/
namespace ThreeCubesResearch.Unscaled
open GUCone.Approx

def rho {R : Type*} [CommRing R] (c l : R) := c*l^3
def P {R : Type*} [CommRing R] (c l : R) := 1+8*rho c l
def L {R : Type*} [CommRing R] (c l : R) := 4*l*(rho c l-1)
def mid {R : Type*} [CommRing R] (q c l t : R) := (q*L c l)^2*t^2-P c l
def top {R : Type*} [CommRing R] (d q c l t : R) := d*t^2*(mid q c l t)^2-L c l
def step (d q c w l : ℤ) := top d q c l 1-P c l*w

variable {n d q c z l w m t : ℤ}

theorem Scale.base (h : Scale n d q c) (hz : 3∣q*z) :
    rho c z ≡ 0 [ZMOD 3] ∧ P c z ≡ 1 [ZMOD 3] ∧
    L c z ≡ -4*z [ZMOD 3] ∧ q*L c z ≡ 0 [ZMOD 3] := by
  have r : rho c z ≡ 0 [ZMOD 3] := by
    apply Int.modEq_zero_iff_dvd.mpr
    rcases h.cases with h1|⟨_,h3⟩
    · have e := h.sq
      rw [h1,one_mul] at e
      rw [show rho c z=(q*z)*(q*z^2) by unfold rho;rw [←e];ring]
      exact dvd_mul_of_dvd_left hz _
    exact dvd_mul_of_dvd_left h3 _
  refine ⟨r,by simpa [P] using (r.mul_left 8).add_left 1,?_,?_⟩
  · simpa [L,mul_neg,neg_mul] using (r.sub_right 1).mul_left (4*z)
  apply Int.modEq_zero_iff_dvd.mpr
  rw [show q*L c z=(q*z)*(4*(rho c z-1)) by unfold L;ring]
  exact dvd_mul_of_dvd_left hz _

theorem Scale.variation (h : Scale n d q c) (hz : 3∣q*z)
    (hm : 3∣m) (t w : ℤ) :
    step d q c w (z+m*t) ≡ step d q c w z+m*t*4 [ZMOD m*3] := by
  obtain ⟨e,_,_,f⟩ := h.base hz
  obtain ⟨b,hb⟩ := hm
  have a : rho c (z+m*t) ≡ rho c z [ZMOD m*3] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-c*t*(z^2+z*m*t+b*m*t^2),by unfold rho;rw [hb];ring⟩
  have r : P c (z+m*t) ≡ P c z [ZMOD m*3] := (a.mul_left 8).add_left 1
  have u : L c (z+m*t) ≡ L c z-4*m*t [ZMOD m*3] := by
    refine ((a.sub_right 1).mul_left (4*(z+m*t))).trans ?_
    obtain ⟨i,hi⟩ := Int.modEq_zero_iff_dvd.mp e
    exact Int.modEq_iff_dvd.mpr ⟨-4*t*i,by unfold L;rw [hi];ring⟩
  have g : mid q c (z+m*t) 1 ≡ mid q c z 1 [ZMOD m*3] := by
    apply Int.ModEq.sub _ r
    apply Int.ModEq.mul_right
    refine (((u.mul_left q).pow 2)).trans ?_
    obtain ⟨i,hi⟩ := Int.modEq_zero_iff_dvd.mp f
    apply Int.modEq_iff_dvd.mpr
    exact ⟨8*q*t*i-16*b*q^2*t^2,by rw [hb];linear_combination 24*b*q*t*hi⟩
  unfold step top
  refine ((((g.pow 2).mul_left _).sub u).sub (r.mul_right w)).trans ?_
  exact Int.modEq_iff_dvd.mpr ⟨0,by ring⟩

theorem Scale.fit (h : Scale n d q c) (hw : 3∣q*(w-d)) (k : ℕ) :
    ∃ l : ℤ, 3∣q*l ∧ P c l*w ≡ top d q c l 1 [ZMOD 3^k] := by
  obtain ⟨_,ep,el,eq⟩ := h.base hw
  have em : mid q c (w-d) 1 ≡ -1 [ZMOD 3] := by
    simpa [mid] using (eq.pow 2).sub ep
  have base : 3∣step d q c w (w-d) := by
    apply Int.modEq_zero_iff_dvd.mp
    refine ((((em.pow 2).mul_left (d*1^2)).sub el).sub (ep.mul_right w)).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨d-w,by ring⟩
  have hd : IsCoprime (3:ℤ) 4 := ⟨-1,1,by decide⟩
  obtain ⟨l,hl,he⟩ := lift (w-d) 4 hd base (fun z m t ez hm =>
    h.variation ((ez.mul_left q).dvd_iff.mpr hw) hm t w) k
  exact ⟨l,(hl.mul_left q).dvd_iff.mpr hw,Int.modEq_iff_dvd.mpr he⟩

#print axioms Scale.fit
end ThreeCubesResearch.Unscaled

import Dec30QCShift
import Dec30QCSlope

/-! The three-adic branch with a³ ≡ b³ modulo nine cannot occur. This includes
both signs of the scale valuation and the equality case. -/
namespace ThreeCubesResearch.QC

variable {a b w u z k s p q l e f g v : ℤ}

def Valid (k s : ℤ) := (3∣s → ¬3∣k) ∧ (3∣k → 27∣k)

theorem valid_scale {m r : ℤ} (hm : ¬3∣m) (hrs : IsCoprime r s) : Valid (m*r^3) s := by
  constructor
  · intro hs
    exact unit_mul hm (unit_pow 3 (Int.prime_three.coprime_iff_not_dvd.mp
      (hrs.symm.of_isCoprime_of_dvd_left hs)))
  · intro hk
    obtain ⟨l,hl⟩ := Int.prime_three.dvd_of_dvd_pow
      ((Int.prime_three.dvd_or_dvd hk).resolve_left hm)
    exact ⟨m*l^3,by rw [hl];ring⟩

theorem poly_const (hs : ¬3∣s) (h : 3∣poly p q l e f g z (3*k) s) : 3∣p := by
  have ht : 3∣poly p q l e f g z (3*k) s - p*s^15 := by
    refine ⟨q*k*s^12 + 3*l*k^2*s^9 + 9*e*z^3*k^3*s^6 +
      27*f*z^6*k^4*s^3 + 81*g*z^9*k^5,?_⟩
    unfold poly
    ring
  have hp : 3∣p*s^15 := by omega
  exact (Int.prime_three.dvd_or_dvd hp).resolve_right (unit_pow 15 hs)

private theorem last (hv : ¬3∣v) (hs : ¬3∣s) (hk : 3∣k → 27∣k)
    (hz : ¬3∣z) (he : ¬3∣e) (h₀ : 2187∣p-729*v^12) (h₁ : 243∣q) (h₂ : 81∣l)
    (hd : 3^7∣poly p q l e f g z (3*k) s) : False := by
  obtain ⟨i,hi⟩ := h₀
  obtain ⟨j,rfl⟩ := h₁
  obtain ⟨m,rfl⟩ := h₂
  rw [show p=729*v^12+2187*i by omega] at hd
  by_cases h : 3∣k
  · obtain ⟨t,rfl⟩ := hk h
    have hu := unit_mul (unit_pow 12 hv) (unit_pow 15 hs)
    have hw : poly (729*v^12+2187*i) (243*j) (81*m) e f g z (3*(27*t)) s =
        729*(v^12*s^15) + 2187*(i*s^15+9*j*t*s^12+243*m*t^2*s^9+
          243*e*z^3*t^3*s^6+19683*f*z^6*t^4*s^3+1594323*g*z^9*t^5) := by
      unfold poly
      ring
    rw [hw] at hd
    omega
  · have hu := unit_mul (unit_mul (unit_mul he (unit_pow 3 hz)) (unit_pow 3 h))
      (unit_pow 6 hs)
    have hw : poly (729*v^12+2187*i) (243*j) (81*m) e f g z (3*k) s =
        27*(e*z^3*k^3*s^6) + 81*((9*v^12+27*i)*s^15+9*j*k*s^12+
          9*m*k^2*s^9+f*z^6*k^4*s^3+3*g*z^9*k^5) := by
      unfold poly
      ring
    rw [hw] at hd
    omega

theorem high (hv : ¬3∣v) (ha : ¬3∣a) (hs : s≠0) (hk : Valid k s)
    (hu : ¬3∣u) (hd : 3^7*s^9 ∣ u*shifted w v (a*w) (3*k) s) : False := by
  have h2 : 3∣a*w → ¬3∣w2 w v := by
    intro ht
    have hw := (Int.prime_three.dvd_or_dvd ht).resolve_left ha
    have hwv : ¬3∣w+v := by omega
    have hn := unit_mul (unit_pow 3 hv) (unit_pow 9 hwv)
    have hh := w2_residue w v
    omega
  have h3 := scale_unit hs hk.1 (by decide : ¬(3:ℤ)∣64) h2 hu
    (p:=w0 w v) (q:=w1 w v) (e:=w3 w v) (f:=w4 w v)
    (dvd_trans (mul_dvd_mul_right (show (3:ℤ)^6∣3^7 by decide) (s^9)) hd)
  have hp : 3^7 ∣ shifted w v (a*w) (3*k) s :=
    cancel_unit hu (dvd_trans (dvd_mul_right _ _) hd)
  have h0 := poly_const (p:=w0 w v) (q:=w1 w v) (l:=w2 w v)
    (e:=w3 w v) (f:=w4 w v) (g:=64) (k:=k) (z:=a*w) h3
    (dvd_trans (show (3:ℤ)∣3^7 by decide) hp)
  have he := w0_residue w v
  have he' : 3∣v^3*(w+v)^9 := by omega
  have h₀ := Int.prime_three.dvd_of_dvd_pow
    ((Int.prime_three.dvd_or_dvd he').resolve_left (unit_pow 3 hv))
  have hw : ¬3∣w := by omega
  have hw3 : ¬3∣w3 w v := by
    have hn := unit_mul (unit_pow 2 hv) (unit_pow 6 hw)
    have hh := w3_residue w v
    omega
  obtain ⟨d,hf⟩ := h₀
  rw [show w = -v+3*d by omega] at hp hw3 hw
  exact last hv h3 hk.2 (unit_mul ha hw) hw3 (w0_last d v) (w1_last d v)
    (w2_last d v) hp

#print axioms high
#print axioms valid_scale

end ThreeCubesResearch.QC

import Dec27IDHesseDen

/-! A total-preserving switch with three prime supports. The Hesse relation
gives the second mark. Pairwise coprimality gives its exact denominator. -/
namespace ThreeCubesResearch.ID.TotalDen

open RyleySquareDenominator

theorem hesse_switch {r s t : ℤ} {u v w a b c m : ℚ} {n : ℤ}
    (hr : r.natAbs.Coprime s.natAbs) (hs : s.natAbs.Coprime t.natAbs)
    (ht : t.natAbs.Coprime r.natAbs) (hm : m=(r*s*t:ℤ)) (h0 : m≠0)
    (ha : (r:ℚ)^3*a=m*u) (hb : (s:ℚ)^3*b=m*v) (hc : (t:ℚ)^3*c=m*w)
    (he : a+b+c=u+v+w)
    (hn : ((u+v+w)/2)^3-3*u*v*w=n) :
    let S := (u+v+w)/2
    let L := (r*s*t).natAbs
    (S-u)^3+(S-v)^3+(S-w)^3=n ∧
    (S-a)^3+(S-b)^3+(S-c)^3=n ∧
    commonDen (S-a) (S-b) (S-c) = commonDen (S-u) (S-v) (S-w) /
      (commonDen (S-u) (S-v) (S-w)).gcd L := by
  have hprod : a*b*c=u*v*w := by
    apply mul_left_cancel₀ (pow_ne_zero 3 h0)
    calc
      m^3*(a*b*c)=((r:ℚ)^3*a)*((s:ℚ)^3*b)*((t:ℚ)^3*c) := by rw [hm]; push_cast; ring
      _ = m^3*(u*v*w) := by rw [ha,hb,hc]; ring
  let S := (u+v+w)/2
  have hu : (S-u)^3+(S-v)^3+(S-w)^3=n := by dsimp [S]; linear_combination hn
  have hf : (S-a)^3+(S-b)^3+(S-c)^3=n := by
    unfold S
    rw [←he] at hn
    have hz : ((a+b+c)/2)^3-3*a*b*c=n := by linear_combination hn-3*hprod
    rw [←he]
    linear_combination hz
  refine ⟨hu,hf,scaled_denominator (m:=r*s*t) (a:=r^3) (b:=s^3) (c:=t^3) hu hf
    ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [←hm,Int.cast_pow]
    linear_combination -ha+(r:ℚ)^3*he
  · rw [←hm,Int.cast_pow]
    linear_combination -hb+(s:ℚ)^3*he
  · rw [←hm,Int.cast_pow]
    linear_combination -hc+(t:ℚ)^3*he
  · simpa only [Int.natAbs_pow] using (hr.pow 3 3)
  · simpa only [Int.natAbs_pow] using (hs.pow 3 3)
  · simpa only [Int.natAbs_pow] using (ht.pow 3 3)

theorem shift_identity {R : Type*} [CommRing R] (a b c : R) :
    a*(b-c)^3+b*(c-a)^3+c*(a-b)^3=(a+b+c)*((b-c)*(c-a)*(a-b)) := by ring

theorem hesse_linear {R : Type*} [CommRing R] (r s t u v : R) :
    (s*u+t*v)*(r^2-s*t)+(t*u+r*v)*(s^2-r*t)+(r*u+s*v)*(t^2-r*s)=0 := by ring

#print axioms hesse_switch
#print axioms shift_identity
#print axioms hesse_linear
end ThreeCubesResearch.ID.TotalDen

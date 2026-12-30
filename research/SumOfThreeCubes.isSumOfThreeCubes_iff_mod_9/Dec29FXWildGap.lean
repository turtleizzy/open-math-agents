import Dec29FXWildGapApprox

/-! The sharp strict cubic threshold and its application to a primitive product. -/
namespace ThreeCubesResearch.FX.WildGap.Reduction
variable {K S : Type*} [CommRing K] [CommRing S] [IsDomain K] [IsDomain S]
  [GCDMonoid K]
variable (r : Reduction K S)
variable {a b c d u v h : K} {i l : ℕ}

theorem step (pb : r.f b ≠ 0) (uu : IsUnit u) (uv : IsUnit v)
    (eq : r.p^l*h = u*a^3-v*b^3) (ap : a = b*c+r.p^i*d)
    (hl : r.e+i < l) : r.f b ∣ r.f d := by
  rcases le_or_gt (2*i) r.e with hi|hi
  · exact r.low pb uu eq ap hi (by omega)
  have dv := r.high pb eq ap hi hl.le
  rw [r.vanish (by omega : 0 < l-(r.e+i)),zero_mul,zero_sub,dvd_neg] at dv
  have uc := r.first_unit pb uv eq (by omega) (by omega) ap
  have unit := (uu.map r.f).mul ((r.unit.map r.f).mul (uc.pow 2))
  rw [show r.f u * (r.f r.w * r.f c ^ 2 * r.f b ^ 2 * r.f d) =
    r.f b^2*((r.f u*(r.f r.w*r.f c^2))*r.f d) by ring,pow_succ (r.f b) 2,
    mul_dvd_mul_iff_left (pow_ne_zero 2 pb),unit.dvd_mul_left] at dv
  exact dv

theorem approximate (pb : r.f b ≠ 0) (uu : IsUnit u) (uv : IsUnit v)
    (eq : r.p^l*h = u*a^3-v*b^3) (hl : r.e+i ≤ l) :
    ∃ c d, a = b*c+r.p^i*d := by
  induction i with
  | zero => exact ⟨0,a,by ring⟩
  | succ i ih =>
    obtain ⟨c,d,ap⟩ := ih (by omega)
    obtain ⟨x,y,hy⟩ := r.lift (r.step pb uu uv eq ap (by omega))
    refine ⟨c+r.p^i*x,y,?_⟩
    rw [ap,hy,pow_succ]
    ring

theorem difference (pb : r.f b ≠ 0) (uu : IsUnit u) (uv : IsUnit v)
    (eq : r.p^l*h = u*a^3-v*b^3) (hl : 3*r.e < 2*l) :
    r.f b^2 ∣ r.f h := by
  obtain ⟨c,d,ap⟩ := r.approximate (i:=l-r.e) pb uu uv eq (by omega)
  have dv := r.high pb eq ap (by omega) (by omega)
  rw [show l-(r.e+(l-r.e))=0 by omega,pow_zero,map_one,one_mul] at dv
  obtain ⟨q,hq⟩ := dv
  refine ⟨r.f b*q+r.f u*r.f r.w*r.f c^2*r.f d,?_⟩
  linear_combination hq

theorem product {x y : K} (py : r.f y ≠ 0) (unit : IsUnit h)
    (eq : x*y=a^3) (gap : x-y=r.p^l*h) (hl : 3*r.e < 2*l) :
    IsUnit (r.f y) := by
  have rp : IsRelPrime r.p y := r.prime.irreducible.isRelPrime_iff_not_dvd.mpr
    (mt (r.ker y).mpr py)
  have co : IsRelPrime x y := by
    intro g gx gy
    have div : g ∣ x-y := dvd_sub gx gy
    rw [gap,unit.dvd_mul_right] at div
    exact rp.pow_left div gy
  obtain ⟨m,s,hs⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr co) eq
  obtain ⟨b,t,ht⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr co.symm) ((mul_comm y x).trans eq)
  have pb : r.f b ≠ 0 := by
    intro h0
    apply py
    rw [←ht,map_mul,map_pow,h0,zero_pow (by decide : 3 ≠ 0),zero_mul]
  have e : r.p^l*h = (s:K)*m^3-(t:K)*b^3 := by
    rw [←gap,←hs,←ht,mul_comm (s:K),mul_comm (t:K)]
  have dv := r.difference pb s.isUnit t.isUnit e hl
  have ub := isUnit_of_dvd_unit ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans dv) (unit.map r.f)
  rw [←ht,map_mul,map_pow]
  exact (ub.pow 3).mul (t.isUnit.map r.f)

theorem gap {x y ν : K} (py : r.f y ≠ 0) (unit : IsUnit ((2:K)*ν))
    (eq : x^3-y^2= -(r.p^(2*l)*ν^2)) (hl : 3*r.e < 2*l) :
    IsUnit (r.f y) := by
  have pos : 0 < l := by omega
  have e : (y+r.p^l*ν)*(y-r.p^l*ν)=x^3 := by
    rw [pow_mul'] at eq
    linear_combination -eq
  have fy : r.f (y-r.p^l*ν) = r.f y := by
    rw [map_sub,map_mul,r.vanish pos,zero_mul,sub_zero]
  rw [←fy]
  exact r.product (fy.symm ▸ py) unit e (by ring) hl

#print axioms difference
#print axioms product
#print axioms gap
end ThreeCubesResearch.FX.WildGap.Reduction

import Dec27IDBasisLinear
import Dec27IDBasisDen

/-! If a divisor of the trace denominator divides the entire index form,
its cube divides both the product and eight times the level. -/

namespace ThreeCubesResearch.ID.Basis.Table

theorem combine_dvd {x y r : ℕ} {m n : ℤ} (hc : x.Coprime y)
    (hr : r ∣ x.lcm y) (hx : (x:ℤ) ∣ m) (hy : (y:ℤ) ∣ n)
    (hd : (r:ℤ) ∣ m-n) : (r:ℤ) ∣ m := by
  rw [hc.lcm_eq_mul] at hr
  have hg := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr hr
  have h1 := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right r x)).trans hx
  have h2 := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right r y)).trans hy
  have h3 := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left r y)).trans hd
  have h4 := dvd_add h3 h2
  rw [sub_add_cancel] at h4
  have h5 : IsCoprime ((r.gcd x:ℕ):ℤ) ((r.gcd y:ℕ):ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact hc.gcd_both _ _
  have h6 := h5.mul_dvd h1 h4
  rwa [←Nat.cast_mul,hg] at h6

theorem content {t : Table} {s k : ℤ} {r : ℕ} {A B : ℚ}
    (ht : t.Good s k) (hr : t.Regular) (hc : t.Chart A B)
    (he : r ∣ A.den.lcm B.den)
    (ha : (r:ℤ) ∣ t.a) (hd : (r:ℤ) ∣ t.d) (hp : (r:ℤ) ∣ t.p)
    (hq : (r:ℤ) ∣ t.q) :
    (r:ℤ) ∣ t.b ∧ (r:ℤ) ∣ t.c ∧ (r:ℤ) ∣ 2*s ∧
    (r:ℤ)^3 ∣ k ∧ (r:ℤ)^3 ∣ 8*(s^3-3*k) := by
  obtain ⟨⟨h1,h2,h3⟩,⟨h4,h5,h6⟩⟩ := extra_den ht hr hc
  have hdens := den_coprime (t.chart_product hr hc)
  have hc' := combine_dvd hdens he h1 h5 (by
    rw [P,show t.c-(t.c+t.p)= -t.p by ring]
    exact dvd_neg.mpr hp)
  have hb' := combine_dvd hdens he h2 h4 (by rw [Q,add_sub_cancel_left];exact hq)
  have hb : (r:ℤ) ∣ t.b := by
    rw [Q] at hb'
    simpa using dvd_sub hb' hq
  have hu := combine_dvd hdens he h3 h6 (by
    rw [u,v,P,Q,show
      2*s-t.a-2*t.c-t.b+(t.c+t.p)-(2*s-t.d-2*t.b-t.c+(t.b+t.q))=
        t.d-t.a+t.p-t.q by ring]
    exact dvd_sub (dvd_add (dvd_sub hd ha) hp) hq)
  have hs : (r:ℤ) ∣ 2*s := by
    rw [show 2*s=t.u s+t.a+t.c+t.b-t.p by unfold u P;ring]
    exact dvd_sub (dvd_add (dvd_add (dvd_add hu ha) hc') hb) hp
  have hk : (r:ℤ)^3 ∣ k := by
    rw [←ht.2.2,G]
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    obtain ⟨c,hc⟩ := hc'
    obtain ⟨d,hd⟩ := hd
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    obtain ⟨l,hs⟩ := hs
    rw [ha,hb,hc,hd,hp,hq,hs]
    exact ⟨(p*q+b*c)*(l-c-b)+b*p*d+c*q*a-(b+c)*p*q,by ring⟩
  refine ⟨hb,hc',hs,hk,?_⟩
  rw [show 8*(s^3-3*k)=(2*s)^3-24*k by ring]
  exact dvd_sub (pow_dvd_pow_of_dvd hs _) (dvd_mul_of_dvd_right hk _)

#print axioms combine_dvd
#print axioms content
end ThreeCubesResearch.ID.Basis.Table

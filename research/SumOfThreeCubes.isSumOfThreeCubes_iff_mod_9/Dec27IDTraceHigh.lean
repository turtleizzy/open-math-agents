import Dec27IDTraceRow

/-! All levels divisible by three have arbitrarily large split traces. -/
namespace ThreeCubesResearch.IDTrace
variable {n m p d a b r z : ℤ}

theorem Stage.residue (s : Stage n 1 p d a b)
    (hn : 3∣n) (ha : a≡1 [ZMOD 3*n]) (hr : d*r=p^2+p+1)
    (hz : d*(p-1)-n*r^2=n*p*z) (hn0 : 0<n) : z≡1 [ZMOD 3] := by
  have hp := s.rp.of_dvd hn
  have hd := s.rd.of_dvd hn
  have h3 : 3∣r := by
    have e : r≡1^2+1+1 [ZMOD 3] := by
      simpa only [one_mul] using ((hd.mul_right r).symm.trans ((show d*r≡p^2+p+1 [ZMOD 3] by rw [hr]).trans
        (((hp.pow 2).add hp).add_right 1)))
    have h0 : r≡0 [ZMOD 3] := e.trans (by decide)
    simpa using h0.dvd
  have hd3 : d^3≡1 [ZMOD 3*n] := by
    obtain ⟨k,hk⟩ := s.rd.symm.dvd
    obtain ⟨l,hl⟩ := hn
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-k*(1+n*k+n*l*k^2),?_⟩
    rw [show d=n*k+1 by omega,hl]
    ring
  have hp' : p≡1+n [ZMOD 3*n] := by
    have h : p*a≡1+n [ZMOD 3*n] := by
      rw [s.first,mul_one]
      exact hd3.add_right n
    simpa using (ha.mul_left p).symm.trans h
  obtain ⟨k,hk⟩ := hp'.symm.dvd
  obtain ⟨l,hl⟩ := hd.symm.dvd
  obtain ⟨u,hu⟩ := hp.symm.dvd
  obtain ⟨j,hj⟩ := h3
  apply Int.modEq_iff_dvd.mpr
  refine ⟨u*z-l-k*d+3*j^2,?_⟩
  apply mul_left_cancel₀ hn0.ne'
  linear_combination hz-d*hk-n*hl+n*z*hu+n*(r+3*j)*hj

theorem trace_large (hn : 0<n) (h3 : 3∣n) (H : ℤ) :
    ∃ p d r z, 0<d ∧ d<p ∧ p<r ∧ d*r=p^2+p+1 ∧
      n*p*r*z=p^3-1-n*r^3 ∧ z≡1 [ZMOD 3] ∧ H< -z := by
  obtain ⟨a,b,c,e,s,ha⟩ := arbitrarily_large (v:=n^3*n) (f:=n) (h:=n^3)
    (2*H.natAbs) (by positivity) hn (by positivity) (by ring) (dvd_mul_of_dvd_right h3 _)
  obtain ⟨p,d,t⟩ := backward hn (by decide : (0:ℤ)<1) (one_mul n) h3 s
  obtain ⟨r,hr⟩ := t.root
  replace hr := hr.symm
  obtain ⟨z,hz⟩ := t.slope hr
  obtain ⟨hp0,hp,hpr⟩ := t.ranked hr
  have hd := t.pos_left.1
  have hl := t.large (by omega) hr hz
  have he : 3*n∣n^3*n := mul_dvd_mul (dvd_pow h3 (by decide : 3≠0)) (dvd_refl _)
  have hz3 := t.residue h3 (s.rp.of_dvd he) hr hz hn
  have := t.mid
  exact ⟨p,d,r,z,hd,hp,hpr,hr,trace hr hz,hz3,by omega⟩

theorem hard_trace (hm : 0 < m) (H : ℤ) :
    ∃ p d r x, 0<d ∧ d<p ∧ p<r ∧ d*r=p^2+p+1 ∧
      3*p*r*x=p^3-1-3*m*r^3 ∧ x≡m [ZMOD 3] ∧ H< -x := by
  obtain ⟨p,d,r,z,h1,h2,h3,h4,he,hz,hl⟩ := trace_large (n:=3*m) (by positivity)
    (dvd_mul_right _ _) (max 0 H)
  refine ⟨p,d,r,m*z,h1,h2,h3,h4,?_,?_,?_⟩
  · linear_combination he
  · simpa using hz.mul_left m
  · nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) (show 0≤ -z by omega),show H< -z by omega]

#print axioms trace_large
#print axioms hard_trace
end ThreeCubesResearch.IDTrace

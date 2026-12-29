import Dec29BlockAccurate
import Dec29BlockCancel

/-! Every denominator prime is removed by a single sufficiently late interval. -/
namespace ThreeCubesResearch.Block

open Stride XS

variable {s : Path} {n D : ℤ} {I J L : ℕ} {A : Vec}

theorem width_exists (A : Vec) : ∃ k, Width k A := by
  obtain ⟨i,gi⟩ := height (A 0)
  obtain ⟨j,gj⟩ := height (A 1)
  obtain ⟨r,gr⟩ := height (A 2)
  refine ⟨i+j+r,fun k => ?_⟩
  fin_cases k
  · exact gi.mono (by omega)
  · exact gj.mono (by omega)
  · exact gr.mono (by omega)

theorem Accurate.integral (a : Accurate s n J) (hn : ¬Represented n)
    (w : Ready s n L) (c : Center s n D A I) (i : Fin 3) : D ∣ A i := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p r hp pd
  have rd : (p:ℤ)^r ∣ D := by simpa using (Int.natCast_dvd.mpr pd)
  obtain ⟨b,hb⟩ := height (coeff A i)
  obtain ⟨d,hd⟩ := height D
  obtain ⟨e,he⟩ := width_exists A
  obtain ⟨t,ht⟩ := height ((p:ℤ)^r)
  obtain ⟨j,hj,k,hk,dv⟩ := a.burst p hp (100*(1+I+J+L+b+d+e+t))
  have li : I≤ j := by omega
  have jl : J≤ j := by omega
  have ll : L≤ j := by omega
  have span := c.span w li ll (he.mono (by omega)) (hd.mono (by omega))
  obtain ⟨l,nl,sl,ct⟩ := span.contact w ll (a.tangent jl dv)
  have v := dv.trans ((dvd_pow_self (s.q j) (by decide : 2≠0)).trans (a.precise _ jl))
  have u := eliminate (M:=p^k) (X:=s.T j) (W:=residual s A D j) rfl c.level (c.plane _ li)
    (by simpa using v) (by simpa using ct) i
  have ne := coeff_ne hn c.nz c.level i
  have g := numerator (x:=s.T j i) (u:=A i) hp rd hk sl (hb.mono (by omega))
    (ht.mono (by omega)) (by omega) nl ne (by simpa [residual] using u)
  exact Int.natCast_dvd.mp (by simpa using g)

theorem Accurate.recover (a : Accurate s n J) : Represented n := by
  by_contra hn
  obtain ⟨L,w⟩ := a.setup hn
  obtain ⟨K,k⟩ := w.persist
  obtain ⟨D,A,c⟩ := center a.dyad k hn
  choose y hy using a.integral hn w c
  apply hn
  refine ⟨y 0,y 1,y 2,mul_left_cancel₀ (pow_ne_zero 3 c.nz) ?_⟩
  have h := c.level
  unfold cube at h
  rw [hy,hy,hy] at h
  linear_combination h

#print axioms Accurate.integral
#print axioms Accurate.recover

end ThreeCubesResearch.Block

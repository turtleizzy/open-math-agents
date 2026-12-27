import Dec27CRFullMarked

/-! At a marked split prime the initial numerator vanishes. The inverse
equation then has a solution to every required order. -/

namespace ThreeCubesResearch.CRSplit.Full
open Whole

variable {b h H K B C D t z : ℤ} {d p k : ℕ}

theorem solve_inverse {q y j : ℤ} (cp : IsCoprime q 3) (hh : q∣h)
    (hy : q∣y^3-b) (hj : q∣j^2+3) :
    ∃ v : ℤ, 4*(h^3-b)*y ≡ h^4+8*b*h+3*v^2 [ZMOD q] := by
  obtain ⟨a,w,e⟩ := cp
  let v := 2*j*y^2*w
  have ev : 3*v-2*j*y^2=q*(-2*j*y^2*a) := by
    unfold v
    linear_combination 2*j*y^2*e
  obtain ⟨r,hr⟩ := hh
  obtain ⟨l,hl⟩ := hy
  obtain ⟨s,hs⟩ := hj
  refine ⟨v,Int.modEq_iff_dvd.mpr ?_⟩
  apply (show IsCoprime q 3 from ⟨a,w,e⟩).dvd_of_dvd_mul_left
  refine ⟨3*r*(h^3+8*b-4*h^2*y)+(-2*j*y^2*a)*(3*v+2*j*y^2)+4*y^4*s-12*l*y,?_⟩
  linear_combination 3*(h^3+8*b-4*h^2*y)*hr+(3*v+2*j*y^2)*ev+4*y^4*hs-12*y*hl

theorem Frame.multiplier (g : Frame b d h H K B C D t z)
    (pp : p.Prime) (kp : 0<k) (kd : p^k∣d) :
    ∃ a : ℤ, ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] → (p:ℤ)^k∣val D t z r^3-b := by
  have pd : p∣d := dvd_trans (dvd_pow_self _ kp.ne') kd
  obtain ⟨hs,hn,a,ha⟩ := g.f.plan.good p pp pd
  have gt := split_gt pp hs
  have h3 : IsCoprime (p:ℤ) 3 :=
    cp_cast pp (by simpa using (prime_two_three pp gt).2)
  obtain ⟨y,_,hy⟩ := Whole.lift_cubic (m:=1) (a:=a) (b:=0)
    pp hs hn (by simpa using ha) (dvd_zero _) k
  have hy' : (p:ℤ)^k∣y^3-b := dvd_trans (pow_dvd_pow _ (by omega : k≤k+1))
    (by simpa using hy)
  obtain ⟨j,hj⟩ := split_sqrt_prime pp hs
  obtain ⟨J,_,hJ⟩ := lift_sign (j:=j) pp hs (by simpa using hj.symm.dvd) k
  have kd' : (p:ℤ)^k∣(d:ℤ) := by exact_mod_cast kd
  obtain ⟨v,hv⟩ := solve_inverse h3.pow_left (dvd_trans kd' g.f.atD) hy' hJ
  obtain ⟨r₀,hr⟩ := g.hit pp (by omega) kp (dvd_trans kd' (mod_multi b d)) hv
  exact ⟨r₀,fun r e => (((hr r e).pow 3).sub_right b).dvd_iff.mpr hy'⟩

theorem assemble_d {x : ℤ} (hd : 0<d)
    (f : ∀ p : ℕ, p.Prime → p∣d → (p:ℤ)^(d.factorization p)∣x) : (d:ℤ)∣x := by
  rw [Int.natCast_dvd]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  by_cases h : k=0
  · simp [h]
  have pd := dvd_trans (dvd_pow_self _ h) hk
  have hl := (hp.pow_dvd_iff_le_factorization hd.ne').mp hk
  rw [←Int.natCast_dvd,Int.natCast_pow]
  exact dvd_trans (pow_dvd_pow _ hl) (f p hp pd)

#print axioms Frame.multiplier
#print axioms assemble_d

end ThreeCubesResearch.CRSplit.Full

import Dec27TurnExtract

/-! Descent on the denominator of a simultaneous point. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn
open Compression

def Transverse (q D E : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ)∣q → (p:ℤ)∣D → (p:ℤ)∣E → False

theorem descend {g D E A f q : ℤ} (hq : q≠0) (he : J f (f+g^3*D)=q^3)
    (hl : q∣A*f+g^2*E) (hc : Transverse q D E) (hr : ((g^3*D:ℤ):ZMod 9)^2=4) :
    Factored f (g^3*D) q := by
  by_cases cp : IsCoprime (-f) (f+g^3*D)
  · have e : (-f)^2-(-f)*(f+g^3*D)+(f+g^3*D)^2=q^3 := by
      unfold J at he
      linear_combination he
    obtain ⟨u,v,h1,h2,h3⟩ := primary_factors cp e (by rwa [neg_add_cancel_left])
    exact ⟨u,v,h1,by linear_combination h2,by rwa [neg_add_cancel_left] at h3⟩
  obtain ⟨p,pp,pf,pg⟩ := DyadicNorm.common_prime cp
  have P := Nat.prime_iff_prime_int.mp pp
  rw [dvd_neg] at pf
  have pq : (p:ℤ)∣q := P.dvd_of_dvd_pow (n:=3) (by
    rw [←he]
    exact dvd_add (dvd_add (dvd_pow pf (by decide : 2≠0))
      (dvd_mul_of_dvd_left pf _)) (dvd_pow pg (by decide : 2≠0)))
  have dv : (p:ℤ)∣g := by
    by_contra hn
    have nd {k : ℕ} : ¬(p:ℤ)∣g^k := fun h => hn (P.dvd_of_dvd_pow h)
    exact hc p pp pq ((P.dvd_or_dvd ((dvd_add_right pf).mp pg)).resolve_left nd)
      ((P.dvd_or_dvd ((dvd_add_right (dvd_mul_of_dvd_right pf A)).mp
        (pq.trans hl))).resolve_left nd)
  obtain ⟨b,hb⟩ := dv
  rw [hb,mul_pow,mul_assoc] at he hr ⊢
  obtain ⟨hb3,nd⟩ := extract_residue pp hr
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := extract P nd pf pq he
  have nj : j≠0 := right_ne_zero_of_mul (hj ▸ hq : (p:ℤ)^2*j≠0)
  have ej : J i (i+b^3*D)=j^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 P.ne_zero)
    rw [hi,hj] at he
    unfold J at he ⊢
    linear_combination he
  have lj : j ∣ (A*p)*i+b^2*E := by
    obtain ⟨x,hx⟩ := hl
    refine ⟨x,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 P.ne_zero)
    rw [hb,hi,hj] at hx
    linear_combination hx
  have cj : Transverse j D E := by
    intro l pr h
    exact hc l pr (h.trans (by rw [hj];exact dvd_mul_left j _))
  rw [hi,hj]
  exact (descend nj ej lj cj hb3).scale p
termination_by q.natAbs
decreasing_by
  rw [hj,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ pp.one_lt
    (by decide : (2:ℕ)≠0)) (Int.natAbs_pos.mpr nj)

#print axioms descend
end ThreeCubesResearch.ReciprocalPlane.Turn

import Dec29ICNPell
import Dec29ICNRankThreePrime

/-! New primes of the changing coefficient must split. -/

namespace ThreeCubesResearch.ICN.Pell

variable {F : Type*} [Field F]

theorem collision {n c u : F}
    (hn : n ≠ 0) (hu : u^3=n) (hc : c^2*u=n) :
    n^2=c^6 := by
  have h : n*c^6 = n*n^2 := by
    calc
      n*c^6 = (c^2*u)^3 := by rw [← hu]; ring
      _ = n*n^2 := by rw [hc]; ring
  exact (mul_left_cancel₀ hn h).symm

theorem different {n c y u v : F}
    (hn : n ≠ 0) (h3 : (3:F) ≠ 0) (h : n^2 ≠ c^6)
    (hu : u^3=n) (hv : v^3=n*y^3)
    (hs : c^2*(v-u)=n*(y-1))
    (he : v^2+v*u+u^2=c^2*(y^2+y+1)) :
    y ≠ 0 ∧ (v/y)^3=n ∧ v/y ≠ u := by
  have hd : v ≠ u*y := by
    intro hx
    by_cases hy : y=1
    · rw [hy,mul_one] at hx
      rw [hx,hy] at he
      have eq : u^2=c^2 := by
        apply mul_left_cancel₀ h3
        linear_combination he
      apply h
      rw [← hu,show (u^3)^2=(u^2)^3 by ring,eq]
      ring
    · apply h
      apply collision hn hu
      apply mul_right_cancel₀ (sub_ne_zero.mpr hy)
      linear_combination hs - c^2*hx
  have hy : y ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hd
    apply pow_ne_zero 3 hd
    rw [hv,h0]
    ring
  exact ⟨hy, by rw [div_pow,hv,mul_div_cancel_right₀ _ (pow_ne_zero 3 hy)],
    fun e => hd ((div_eq_iff hy).mp e)⟩

theorem split_prime {p : ℕ} [Fact p.Prime] {n c y u v : ZMod p}
    (hn : n ≠ 0) (h3 : (3:ZMod p) ≠ 0) (h : n^2 ≠ c^6)
    (hu : u^3=n) (hv : v^3=n*y^3)
    (hs : c^2*(v-u)=n*(y-1))
    (he : v^2+v*u+u^2=c^2*(y^2+y+1)) :
    p%3 ≠ 2 := by
  obtain ⟨_,e,hne⟩ := different hn h3 h hu hv hs he
  exact fun hp => hne (Line.RankThree.cube_injective hp (e.trans hu.symm))

theorem bound_gcd {R : Type*} [CommRing R] (n c u : R) :
    n*(n^2-c^6) = c^6*(u^3-n) -
      (c^2*u-n)*((c^2*u)^2+c^2*u*n+n^2) := by ring

#print axioms collision
#print axioms different
#print axioms split_prime
#print axioms bound_gcd

end ThreeCubesResearch.ICN.Pell

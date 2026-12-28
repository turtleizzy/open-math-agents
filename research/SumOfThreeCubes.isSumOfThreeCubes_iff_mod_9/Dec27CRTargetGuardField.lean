import Dec27CRTargetSextic

/-! The marked quadratic avoids zeros of both the cubic residual and
the sextic at unmarked odd primes. For the prime 13 the starting
value can be prescribed separately. -/
namespace ThreeCubesResearch.CRSplit.Full
open Polynomial

variable {b H K B c₀ D t z : ℤ} {p : ℕ}

def Safe {R : Type*} [CommRing R] (n x : R) : Prop :=
  x^3-n≠0 ∧ sextic n x≠0

theorem Chart.safe_large (c : Chart b H K B c₀ D t z) (hp : p.Prime) (gt : 18<p) :
    ∃ r : ZMod p, Safe (b:ZMod p) (val (D:ZMod p) t z r) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f : (ZMod p)[X] := (X^3-C (b:ZMod p))*
    (X^6-C (20*(b:ZMod p))*X^3-C (8*(b:ZMod p)^2))
  have bd : f.natDegree=9 := by unfold f;compute_degree!
  have nf : f≠0 := fun h => by simp [h] at bd
  obtain ⟨r,hr⟩ := c.avoid hp (by omega) f nf (by omega)
  refine ⟨r,?_⟩
  simpa [f,Safe,sextic, mul_eq_zero,not_or] using hr

theorem Chart.safe_inert (c : Chart b H K B c₀ D t z) (hp : p.Prime)
    (gt : 6<p) (hi : p%3=2) :
    ∃ r : ZMod p, Safe (b:ZMod p) (val (D:ZMod p) t z r) := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases root : ∃ x : ZMod p, sextic (b:ZMod p) x=0
  · obtain ⟨x,hx⟩ := root
    have cb := InertPrimeCancellation.cube_bijective (p:=p) hi
    obtain ⟨a,ha⟩ := cb.surjective (b:ZMod p)
    obtain ⟨d,hd⟩ := cb.surjective (20*(b:ZMod p)-x^3)
    change a^3=(b:ZMod p) at ha
    change d^3=20*(b:ZMod p)-x^3 at hd
    let f : (ZMod p)[X] := (X-C a)*(X-C x)*(X-C d)
    have bd : f.natDegree=3 := by unfold f;compute_degree!
    have nf : f≠0 := fun h => by simp [h] at bd
    obtain ⟨r,hr⟩ := c.avoid hp (by omega) f nf (by omega)
    let k := val (D:ZMod p) t z r
    have hn : ((k-a)*(k-x))*(k-d)≠0 := by simpa [f,k] using hr
    refine ⟨r,?_,?_⟩
    · intro e
      have eq : k=a := cb.injective ((sub_eq_zero.mp e).trans ha.symm)
      exact hn (by simp [eq])
    intro e
    change sextic (b:ZMod p) k=0 at e
    unfold sextic at e hx
    have h : (k^3-x^3)*(k^3-d^3)=0 := by
      rw [hd]
      linear_combination e-hx
    rcases mul_eq_zero.mp h with h|h
    · have eq : k=x := cb.injective (sub_eq_zero.mp h)
      exact hn (by simp [eq])
    have eq : k=d := cb.injective (sub_eq_zero.mp h)
    exact hn (by simp [eq])
  obtain ⟨r,hr⟩ := c.large hp gt
  exact ⟨r,hr,fun h => root ⟨_,h⟩⟩

theorem Chart.safe (c : Chart b H K B c₀ D t z) (hp : p.Prime) (gt : 3<p)
    (h7 : p≠7) (nb : ¬(p:ℤ)∣b) (hz : p=13 → (13:ℤ)∣z) :
    ∃ r : ZMod p, Safe (b:ZMod p) (val (D:ZMod p) t z r) := by
  by_cases lg : 18<p
  · exact c.safe_large hp lg
  by_cases eq : p=13
  · subst p
    have h : (z:ZMod 13)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr (hz rfl)
    have h₀ : ∀ n : ZMod 13, n≠0 → Safe n 0 := by unfold Safe;decide +kernel
    exact ⟨0,by simpa [val,h] using h₀ _ (cast_ne nb)⟩
  by_cases e5 : p=5
  · subst p
    obtain ⟨r,hr⟩ := c.small hp (by decide) (by decide)
    have h₀ : ∀ n x : ZMod 5, x^3-n≠0 → Safe n x := by unfold Safe;decide +kernel
    exact ⟨r,h₀ _ _ hr⟩
  have hh : p=11 ∨ p=17 := by interval_cases p <;> norm_num at *
  exact c.safe_inert hp (by omega) (by omega)

#print axioms Chart.safe
end ThreeCubesResearch.CRSplit.Full

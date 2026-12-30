import Dec30NXQData

/-! If the imaginary coefficient is a unit modulo three, the rational input is plus or minus one modulo nine. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual CubicJacobi CubicLocal CubicFrobenius QuadraticAlgebra

set_option maxHeartbeats 2000000

namespace Tangent

variable {n : ℤ} {C : Eis}

theorem Good.unit_rotate (g : Good n C) (j : ¬3∣C.im) (i : 3∣(root*C).im) :
    9∣n^2-1 := by
  have a : ¬3∣n := by
    intro t
    exact j (g.real 3 Nat.prime_three t)
  have z : n.natAbs≠0 := by omega
  let l := n.natAbs.primeFactorsList
  have p : ∀ q∈l, Nat.Prime q := fun _ h => Nat.prime_of_mem_primeFactorsList h
  have e : (l.prod:ℤ)=n ∨ (l.prod:ℤ)= -n := by
    unfold l
    rw [Nat.prod_primeFactorsList z]
    rcases Int.natAbs_eq n with h|h <;> omega
  have v : (root*C).norm=C.norm := by rw [map_mul,show root.norm=1 by decide +kernel,one_mul]
  obtain ⟨r,k⟩ := g.list p e
  have b := rotated (g.balance p e v i) r (fun q hq =>
    ⟨fun t => by subst q;exact j (k 3 hq),k q hq⟩)
  rcases e with e|e <;> rw [e] at b <;> simpa using b

theorem Good.tame (g : Good n C) (j : ¬3∣C.im) : 9∣n^2-1 := by
  by_cases k : 3∣C.re-C.im
  · exact g.unit_rotate j (by simpa [im_mul,root,sub_eq_add_neg] using k)
  have e : 3∣C.re := by
    by_contra l
    apply g.tri
    have h : 3∣C.re+C.im := by
      have a : C.re%3=1 ∨ C.re%3=2 := by omega
      have b : C.im%3=1 ∨ C.im%3=2 := by omega
      rcases a with a|a <;> rcases b with b|b <;> omega
    rw [norm_formula,show C.re^2-C.re*C.im+C.im^2=(C.re+C.im)^2-3*(C.re*C.im) by ring]
    exact dvd_sub (dvd_pow h (by decide)) (dvd_mul_right _ _)
  apply g.conjugate.unit_rotate (by simpa using j)
  rw [im_mul,im_star,re_star]
  convert e using 1
  simp [root]

theorem Good.unit_residue (g : Good n C) (j : ¬3∣C.im) : n%9=1 ∨ n%9=8 := by
  have t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr (g.tame j)
  push_cast at t
  have u : (n:ZMod 9)=1 ∨ (n:ZMod 9)=8 :=
    (show ∀ a : ZMod 9, a^2-1=0 → a=1 ∨ a=8 by decide) _ t
  rw [←Int.cast_one,←Int.cast_ofNat (n:=8),ZMod.intCast_eq_intCast_iff',
    ZMod.intCast_eq_intCast_iff'] at u
  norm_num at u
  omega

#print axioms Good.tame
#print axioms Good.unit_residue
end Tangent

end ThreeCubesResearch.NX

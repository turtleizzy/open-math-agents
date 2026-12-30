import Dec30QCKitRays
import Dec30QCKitPack

/-! Inert prime radicands make one coordinate condition sufficient even at a ramified prime. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {k p : ℕ}

theorem get_base (k M : ℕ) : ∃ b : Base k, ∀ i, M < b.a i := by
  obtain ⟨a,inj,h⟩ := many_primes k M
  exact ⟨⟨a,inj,fun i => (h i).1,fun i => (h i).2.2⟩,fun i => (h i).2.1⟩

namespace Base

variable (b : Base k)

def rad (d : Ray k) : ℤ := b.c d.val

theorem no_cube (d : Ray k) : ¬∃ z : ℤ, z^3=b.rad d := b.not_cube (ray_nz d)

theorem away (hp : p.Prime) (e : ∀ i, p ≠ b.a i) (x : Labels k) : ¬p∣b.c x :=
  hp.coprime_iff_not_dvd.mp (b.cop (fun i => (Nat.coprime_primes hp (b.pp _)).mpr (e i)) x)

theorem skip (i : Fin k) (x : Labels k) (h : x i = 0) : ¬b.a i ∣ b.c x := by
  apply (b.pp i).coprime_iff_not_dvd.mp
  apply Nat.coprime_prod_right_iff.mpr
  intro j _
  by_cases t : i=j
  · subst j
    simp [h]
  exact ((Nat.coprime_primes (b.pp i) (b.pp j)).mpr (b.inj.ne t)).pow_right _

theorem tests : Tests (fun d : Ray k => {p | Local (b.rad d) p}) := by
  intro p hp
  by_cases z : ∃ i, p = b.a i
  · obtain ⟨i,rfl⟩ := z
    refine ⟨fun x => x i,fun a y e d f => ?_⟩
    have t : d.val i=0 := by change a i=y i at e;rw [f,Pi.sub_apply,e,sub_self]
    exact at_inert hp (b.inert i) (b.skip i _ t)
  push Not at z
  obtain ⟨f,h⟩ := color hp
  refine ⟨fun x => f (b.c x),fun a y e d g => ?_⟩
  obtain ⟨t,u⟩ := b.carry a y
  rw [←g] at u
  exact h _ _ _ t (b.away hp z a) (b.away hp z y) e u

#print axioms tests
end Base

end Kit

end ThreeCubesResearch.QC

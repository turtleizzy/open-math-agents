import Dec30QCRotorDatum

/-! Six odd prime centers constrain every prime, to every depth, with no restriction on the height constant. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
attribute [local instance] sixSize
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


open Stride DyadicCount FX.Mesh RootBarrier
variable {n D C : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {J B Y r p q : ℕ}


theorem spread (f : Row n F) (s : Slow 1 3 F) (cp : ∀ j, MeshSharp.AtPrime F (P.p j) D A)
    (nz : ∀ i, factor A i ≠ 0) (hp : p.Prime) : MeshSharp.AtPrime F p D A := by
  by_cases member : ∃ j, P.p j=p
  · obtain ⟨j,rfl⟩ := member
    exact cp j
  intro e i
  let W := |factor A i| *(p:ℤ)^(e*5)
  have hw : 0 ≤ W := by unfold W; positivity
  obtain ⟨d,large⟩ := large_power hp W
  let Q := p^d
  have hQ : 0 < Q := pow_pos hp.pos _
  obtain ⟨m,N,h⟩ := datum f s cp Q hQ i
  obtain ⟨j,high⟩ := large_power hp (max N ((m:ℤ)*W))
  let R := p^j*p^e
  have rlo : p^j ≤ R := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
  have hnr : N < R := (show N < p^j by exact_mod_cast ((le_max_left _ _).trans_lt high)).trans_le rlo
  have hwr : (m:ℤ)*W < R := ((le_max_right _ _).trans_lt high).trans_le
    (by exact_mod_cast rlo)
  let Y := Q*R
  have py : Y=p^(d+(j+e)) := by simp only [pow_add]; rfl
  have fr : Free P (Y^4) := by
    intro l
    rw [py]
    exact (((Nat.coprime_primes (P.prime l) hp).mpr
      (fun he => member ⟨l,he⟩)).pow_right _).pow_right _
  obtain ⟨U,a,t,ht,small,dvd⟩ := h Y R hnr rfl fr
  have pe : p^e ∣ Y^2 := dvd_pow
    ((dvd_mul_left _ _).trans (dvd_mul_left R Q)) (by decide)
  have b : Y^2=p^((d+(j+e))*2) := by rw [py,pow_mul]
  apply a.pass f hp b pe ht (nz i) dvd
  rw [Nat.cast_pow]
  exact thin hw large hwr rfl small

#print axioms spread

end
end Rotor

end ThreeCubesResearch.QC

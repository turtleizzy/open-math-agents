import Dec30QCPatchEliminate

/-! The line and charge constraints contradict the projected width whenever the tests pass at a nontrivial denominator prime. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

variable {u : Vec} {E : ℕ}

theorem Supply.relax (a : Supply E H M) (l : d ∣ E) : Supply d H M :=
  ⟨a.1,a.2.of_dvd_right l⟩

theorem Pole.exclude (h : Pole n D A U p B) (a : Supply (d*D.natAbs) H G) : G.Coprime B := by
  obtain ⟨j,e⟩ := h.e
  rw [e]
  exact (a.2.of_dvd_right ((Int.natCast_dvd.mp h.dp).trans
    (dvd_mul_left D.natAbs d))).pow_right _

theorem Screen.blocked (s : Screen n T D A d X R Z)
    (b : Range R Q) (l : L ≤ R) (h : Pole n D A U p (Q^2))
    (near : ∀ q : ℕ, 0 < q → Q^2 ∣ q → ∀ i, (↑(Q^2:ℕ):ℤ) ∣ T q i-U i)
    (m : Normalized G₀ Z (X^3) L Q) (a : Supply (d*D.natAbs) (Z^95) G₀)
    (v0 : Projected A U v n.natAbs L Q)
    (y : Lifted A U v u (d*D.natAbs) n.natAbs (X^3) G₀ Q Z r g) : False := by
  let G := G₀*g
  let q := G*Q^2
  have supplyG : Supply (d*D.natAbs) (Z^95) G := a.grow y.chosen le_rfl
  have hr : R < q := b.beyond s.frame supplyG.pos
  have pq : 0 < q := Nat.zero_lt_of_lt hr
  have right := near q pq (dvd_mul_left _ _)
  have left := s.tests.cover s.row (pow_pos s.frame.zpos 95)
    (supplyG.relax (dvd_mul_right _ _)) pq (dvd_mul_right G (Q^2))
  have blend := blend y.left y.right left right (h.exclude supplyG)
  have z := s.pin (y.brief s.frame s.cost m.gpos b.pq) hr
    (y.veil s.frame b (m.scale b l)) blend
  obtain ⟨i,kill⟩ := h.kill right y.right z
  obtain ⟨j,nz⟩ := v0.off
  have w : (↑(Q^2:ℕ):ℤ) ∣ Block.coeff A i*(r:ℤ)*gap A v j := by
    have co : IsCoprime (↑(Q^2:ℕ):ℤ) (G₀:ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using (h.exclude a).symm)
    apply co.dvd_of_dvd_mul_left
    rw [show (G₀:ℤ)*(Block.coeff A i*(r:ℤ)*gap A v j)=Block.coeff A i*gap A u j by
      rw [y.proj];ring]
    exact kill j
  exact mul_ne_zero (mul_ne_zero (s.nonvanishing i) (by exact_mod_cast y.chosen.pos.ne')) nz
    (MeshSharp.zero_of_small_dvd w (s.small_gap b v0 l y.chosen.bound i j))

#print axioms Screen.blocked

end
end Patch

end ThreeCubesResearch.QC

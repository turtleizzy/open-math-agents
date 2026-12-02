import SquarefreeAlmostPrimeCubics
import CubicHarmonicRoughDeletion
import CubicHarmonicRootLabels

/-! On one scale, exclude any prescribed bounded number of additional
primes, even when their values are chosen after the scale. -/
noncomputable section
namespace ThreeCubesResearch.RoughCubicFiniteExclusions
open Finset PrimeDenominatorForms SquarefreeMertensBlocks SquarefreeBonferroni
  SquarefreeCubicParameters SquarefreeCubicSpacing SquarefreeCubicDensities
  CubicHarmonicRoughRows CubicHarmonicRootLabels CubicHarmonicRoughDeletion
open scoped Classical

def multiples (a b c d : ℤ) (X p : ℕ) :=
  (box X).filter fun z => z.1.Coprime z.2 ∧ (p:ℤ)∣val a b c d z

theorem cost_prime {a b c d : ℤ} {X p : ℕ} (xp : 0<X) (pr : p.Prime)
    (lead : (a:ZMod p)≠0) : (multiples a b c d X p).card≤3*(8*X^2/p+1) := by
  let : Fact p.Prime := ⟨pr⟩
  let row (r : ℕ) := (box X).filter fun z => z.1.Coprime z.2 ∧ (z.1:ZMod p)=(r:ZMod p)*z.2
  have sub : multiples a b c d X p⊆(labels a b c d p).biUnion row := by
    intro z hz
    obtain ⟨inside,cp,dv⟩ := mem_filter.mp hz
    obtain ⟨r,hr,eq⟩ := of_factor lead cp dv
    exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨inside,cp,eq⟩⟩
  calc _ ≤ _ := card_le_card sub
       _ ≤ ∑r∈labels a b c d p,(row r).card := card_biUnion_le
       _ ≤ ∑_r∈labels a b c d p,(8*X^2/p+1) := sum_le_sum (fun r _ => count_class X p xp pr.pos r)
       _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
                       Nat.mul_le_mul_right (8*X^2/p+1) (@CubicHarmonicRootLabels.card a b c d p _ lead)

theorem uniform (mertens : MertensInput) {a b c d : ℤ} (ha : a≠0) (cop : IsCoprime a d)
    (irr : Irreducible (polynomial a b c d)) (B L : ℕ) :
    ∃Y : ℕ,L<Y ∧ 1<Y ∧ ∀S : Finset ℕ,S.card≤B → (∀p∈S,p.Prime ∧ Y<p) →
    ∃z : ℕ×ℕ,z.1.Coprime z.2 ∧ val a b c d z≠0 ∧ Squarefree (val a b c d z).natAbs ∧
      (val a b c d z).natAbs<Y^43 ∧ (∀p : ℕ,p.Prime → p∣(val a b c d z).natAbs → Y<p) ∧
      ∀p∈S,¬p∣(val a b c d z).natAbs := by
  obtain ⟨K,sl⟩ := beyond_slopes a b c d ha irr
  let A := a.natAbs+b.natAbs+c.natAbs+d.natAbs
  let H := 8*A+2
  obtain ⟨Z,large,z2,many⟩ := rough_abundance mertens a b c d cop
    (3*H+32+27*B) (max (L+1) (max K H))
  let X := Z^98
  let Y := Z^7
  let T := H*Z^147
  let V := survivors a b c d X (pool Y)
  let bad := removed a b c d X Y T
  have zp : 0<Z := by omega
  have xp : 0<X := pow_pos zp _
  have yp : 0<Y := pow_pos zp _
  have zy : Z≤Y := Nat.le_self_pow (by decide) _
  have hZ : H≤Z := (le_max_right ..).trans ((le_max_right ..).trans large)
  have ky : K≤Y := (le_max_left ..).trans ((le_max_right ..).trans (large.trans zy))
  have ly : L<Y := (Nat.lt_succ_self _).trans_le ((le_max_left ..).trans (large.trans zy))
  have x147 : X≤Z^147 := Nat.pow_le_pow_right zp (by decide)
  have h₂ : 2≤H := by dsimp [H];omega
  have top : 2*X≤T := Nat.mul_le_mul h₂ x147
  have hA : 8*A≤H^2 := (by dsimp [H];omega : 8*A≤H).trans (Nat.le_self_pow (by decide) H)
  have height : A*(2*X)^3≤T^2 := calc
    _ = 8*A*(Z^147)^2 := by dsimp [X];ring
    _ ≤ H^2*(Z^147)^2 := Nat.mul_le_mul_right _ hA
    _ = T^2 := by dsimp [T];ring
  have cost := @CubicHarmonicRoughDeletion.cost a b c d X Y T xp yp (fun p pp lt => sl p pp (ky.trans_lt lt))
  have qu : 8*X^2/Y=8*Z^189 := by
    rw [show 8*X^2=(8*Z^189)*Y by dsimp [X,Y];ring,Nat.mul_div_cancel _ yp]
  have z189 : Z^189≤Z^195 := Nat.pow_le_pow_right zp (by decide)
  have z147 : Z^147≤Z^195 := Nat.pow_le_pow_right zp (by decide)
  have z195 : 1≤Z^195 := pow_pos zp _
  have badcount : bad.card≤(3*H+32)*Z^195 := by
    rw [qu] at cost
    apply cost.trans
    dsimp only [T]
    calc _ ≤ 3*(H*Z^195)+4*(8*Z^195) := by gcongr
         _ = _ := by ring
  refine ⟨Y,ly,(show 1<Z by omega).trans_le zy,?_⟩
  intro S count good
  let extra := S.biUnion (multiples a b c d X)
  have each (p) (hp : p∈S) : (multiples a b c d X p).card≤27*Z^195 := by
    obtain ⟨pr,py⟩ := good p hp
    have ac : a.natAbs≤H := by dsimp [H,A];omega
    have lead : (a:ZMod p)≠0 := fun e => (not_le.mpr (ac.trans_lt ((hZ.trans zy).trans_lt py)))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)))
    have div : 8*X^2/p≤8*X^2/Y := Nat.div_le_div_left py.le yp
    rw [qu] at div
    exact (cost_prime xp pr lead).trans (by nlinarith only [div,z189,z195])
  have exbound : extra.card≤27*B*Z^195 := calc
    _ ≤ ∑p∈S,(multiples a b c d X p).card := card_biUnion_le
    _ ≤ ∑_p∈S,(27*Z^195) := sum_le_sum each
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
      simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_right (27*Z^195) count
  have notsub : ¬V⊆bad∪extra := by
    intro sub
    have upper := (card_le_card sub).trans (card_union_le ..)
    change (3*H+32+27*B)*Z^195<V.card at many
    nlinarith only [upper,many,badcount,exbound]
  obtain ⟨z,hz,out⟩ := not_subset.mp notsub
  obtain ⟨inside,raw⟩ := mem_filter.mp hz
  have rough : Rough a b c d Y z := by
    intro p hp dv
    have yes : actualHit a b c d z p=true := by
      apply decide_eq_true
      simpa [CubicHarmonicRoughRows.val,form,value] using dv
    have bad := raw p hp
    rw [yes] at bad
    contradiction
  obtain ⟨cp,nz,sq⟩ := clean ha irr xp top height inside rough (fun h => out (mem_union_left _ h))
  refine ⟨z,cp,nz,sq,?_,?_,?_⟩
  · have ab : 8*A<Y := by
      have h : 8*A<H := by dsimp [H];omega
      exact h.trans_le (hZ.trans zy)
    calc _ ≤ A*(2*X)^3 := value_natAbs_le a b c d (mem_Ico.mp (mem_product.mp inside).1).2.le
                              (mem_Ico.mp (mem_product.mp inside).2).2.le
         _ = 8*A*Y^42 := by dsimp [X,Y];ring
         _ < Y*Y^42 := Nat.mul_lt_mul_of_pos_right ab (pow_pos yp _)
         _ = _ := by rw [mul_comm,pow_succ Y 42]
  · intro p pr dv
    by_contra! le
    exact rough p ((mem_pool p Y).mpr ⟨pr,le⟩) (Int.natCast_dvd.mpr dv)
  · intro p hp dv
    exact out (mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨inside,cp,Int.natCast_dvd.mpr dv⟩⟩))

#print axioms uniform
end ThreeCubesResearch.RoughCubicFiniteExclusions

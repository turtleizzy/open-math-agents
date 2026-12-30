import Dec30NXSyncPart

/-! Combining a base seed with compatible residues with unit norm at a coprime modulus. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {m n B K S s : ℤ}

theorem bound_unit {b : ℤ} (j : ℕ) (h : IsCoprime b m) : Bound m j b := by
  intro p hp d v
  have e := (dvd_pow_self _ (Nat.succ_ne_zero j)).trans v
  exact (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp (restrict h e (dvd_refl _)) d

theorem extend (hb : B≠0) (hb3 : 3*n∣B) (hm : m≠0) (c : IsCoprime B m)
    (sz : Bound B 2 S) (sk : Bound B 1 K) (q : S^3 ≡ n-K [ZMOD B^25])
    (g : Good (B*m) n K) (j : IsCoprime K m) (w : Part m s) (e : s^3 ≡ n-K [ZMOD m^25])
    (H : ℤ) :
    ∃ X : Eis, ∃ z : ℤ, EqE (B*m) 1 X ∧ S ≡ z [ZMOD B] ∧ s ≡ z [ZMOD m] ∧
      z^3+K*X.norm=n ∧ H < |z| := by
  have d : 3∣B := (dvd_mul_right _ _).trans hb3
  obtain ⟨u,i,l⟩ := crt (c.pow (m:=25) (n:=25)) S s
  have bz := merge_part hb hm c sz.split w i l
  have bk := bound_merge sk (bound_unit 1 j) (Int.ModEq.refl _) (Int.ModEq.refl _)
  have f : u^3 ≡ n-K [ZMOD (B*m)^25] := by
    rw [mul_pow]
    exact merge c.pow ((i.symm.pow 3).trans q) ((l.symm.pow 3).trans e)
  obtain ⟨b,y,hb',b',y'⟩ := bk.split
  have t3 := dvd_mul_of_dvd_left d m
  have ny : y≠0 := fun h => bk 3 Nat.prime_three t3 (by rw [hb',h];simp)
  obtain ⟨X,z,x,o,h,l'⟩ := patch₂ (mul_ne_zero hb hm) t3 ((dvd_mul_left _ _).trans
    (dvd_mul_of_dvd_left hb3 _)) (dvd_refl _) bz
    ⟨b,y,hb',b'.trans (pow_dvd_pow _ (by decide)),y',ny⟩ f g H
  exact ⟨X,z,x,(i.of_dvd (dvd_pow_self _ (by decide))).trans (o.of_mul_right _),
    (l.of_dvd (dvd_pow_self _ (by decide))).trans (o.of_mul_left _),h,l'⟩

#print axioms extend

end Sync

end ThreeCubesResearch.NX

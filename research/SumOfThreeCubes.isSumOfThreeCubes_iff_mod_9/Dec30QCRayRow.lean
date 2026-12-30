import Dec30QCRayLift

/-! The squared-coordinate bounds when the chosen embeddings have unit denominator. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

namespace Branch

variable {n c : ℤ} {b : Branch n c} {m t u : ℤ} {x y : Vec}

theorem QuotAt.eval (e : b.QuotAt m t x) (h : IsCoprime m (b.W t))
    (r : m ∣ t^3-c) : m ∣ cube x-n := by
  have f : b.W t^3 * cube x ≡ cube (b.X t) [ZMOD m] := by
    unfold cube
    rw [mul_add,mul_add,←mul_pow,←mul_pow,←mul_pow]
    exact (((e 0).pow 3).add ((e 1).pow 3)).add ((e 2).pow 3)
  have g : n*b.W t^3 ≡ cube (b.X t) [ZMOD m] := by
    rw [Int.modEq_iff_dvd,b.cube_eq]
    exact dvd_mul_of_dvd_right r _
  apply (show IsCoprime m (b.W t^3) from h.pow_right).dvd_of_dvd_mul_left
  rw [mul_sub,mul_comm _ n]
  exact (g.trans f.symm).dvd

theorem QuotAt.eq (e : b.QuotAt m t x) (f : b.QuotAt m u y) (h : IsCoprime m (b.W t))
    (d : t ≡ u [ZMOD m]) (i : Fin 3) : x i ≡ y i [ZMOD m] := by
  have hw : b.W t ≡ b.W u [ZMOD m] :=
    Int.ModEq.refl _ |>.sub (d.mul_left _)
  have ha : b.alpha t ≡ b.alpha u [ZMOD m] :=
    Int.ModEq.refl _ |>.sub ((d.pow 2).mul_left _)
  have hb : b.beta t ≡ b.beta u [ZMOD m] :=
    Int.ModEq.refl _ |>.sub (d.mul_left _)
  have hx : b.X t i ≡ b.X u i [ZMOD m] := (ha.mul_right _).sub (hb.mul_right _)
  have z := ((e i).trans hx).trans ((f i).symm.trans (hw.symm.mul_right _))
  rw [Int.modEq_iff_dvd]
  exact h.dvd_of_dvd_mul_left (by rw [mul_sub];exact z.dvd)

theorem place_row (b : Branch n c) (hc : ¬∃ z : ℤ, z^3=c) :
    ∃ (B : ℤ) (T : ℕ → Vec), 0 < B ∧ Row n b.places T ∧ Sharp B b.places T := by
  let B := max (cost b.s c b.R) (gap c b.R)
  obtain ⟨a,ha,g⟩ := b.good_roots
  have d (q : ℕ) : (q:ℤ) ∣ ((q^2:ℕ):ℤ) := by rw [Nat.cast_pow];exact dvd_pow_self _ (by decide)
  let specs (q : ℕ) (X Y : Vec) := Over b.places q →
    b.QuotAt (q:ℤ) (a (q^2)) X ∧ (∀ i, Y i ≡ X i [ZMOD (q:ℤ)]) ∧
      (q:ℤ)^2 ∣ cube Y-n ∧ Bounds B q Y
  have pick (q : ℕ) : ∃ X Y, specs q X Y := by
    by_cases hq : Over b.places q
    · obtain ⟨ht,cp⟩ := ha (q^2) (hq.pow 2)
      have quot : ∃ x, b.QuotAt ((q^2:ℕ):ℤ) (a (q^2)) x := by
        obtain ⟨u,v,w⟩ := cp
        refine ⟨v • b.X (a (q^2)),fun i => ?_⟩
        rw [Int.modEq_iff_dvd,Pi.smul_apply,smul_eq_mul]
        exact ⟨u*b.X (a (q^2)) i,by linear_combination -b.X (a (q^2)) i*w⟩
      obtain ⟨x,hx⟩ := quot
      have u := hx.eval cp ht
      rw [Nat.cast_pow] at u
      have k := hx.restrict (d q)
      have z := dvd_trans (d q) ht
      obtain ⟨y,f⟩ := approximation b hc hq.1 u z (cp.of_isCoprime_of_dvd_left (d q))
        (b.track z (fun i => (k i).dvd))
      exact ⟨x,y,fun _ => ⟨k,f⟩⟩
    exact ⟨0,0,fun e => (hq e).elim⟩
  choose X T e using pick
  refine ⟨B,T,(gap_pos _ _).trans_le (le_max_right _ _),
    ⟨fun q h => (e q h).2.2.1,?_⟩,fun q h => (e q h).2.2.2⟩
  intro q r hr dv i
  have hq := hr.down dv
  have u := (ha _ (hq.pow 2)).2.of_isCoprime_of_dvd_left (d q)
  have z := (g (q^2) (r^2) (hr.pow 2) (pow_dvd_pow_of_dvd dv 2)).of_dvd (d q)
  have t : (q:ℤ) ∣ (r:ℤ) := by exact_mod_cast dv
  have l := (e q hq).1.eq ((e r hr).1.restrict t) u z i
  exact (((e q hq).2.1 i).trans l).trans (((e r hr).2.1 i).symm.of_dvd t)

#print axioms place_row
end Branch

end Kit

end ThreeCubesResearch.QC

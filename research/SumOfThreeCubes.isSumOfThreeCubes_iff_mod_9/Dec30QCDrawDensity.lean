import Dec30QCDrawDigit

/-! A uniform residue bound for one pair of slopes. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Finset

variable {m : ℤ} {A : Anchor m} {K : Pack A} {L d : ℕ}

namespace Pack.Plan

variable (w : K.Plan) (s : Finset (K.Sample L))

def Flat (d : ℕ) : Prop := ∀ x ∈ s, ∀ y ∈ s,
  w.u x ≡ w.u y [ZMOD (d:ℤ)] ∧ w.v x ≡ w.v y [ZMOD (d:ℤ)]

theorem flat_count (hd : 0 < d) (dl : d ∣ L) (h : w.Flat s d) :
    s.card * Fintype.card (K.Labels d) ≤
      Fintype.card K.Base * ((L/K.S d)*(L/K.S d)) := by
  let f : (s × K.Labels d) → K.Sample (L/K.S d) := fun x =>
    (K.replace x.1.val.1 x.2, K.digit hd dl x.1.val.2.1, K.digit hd dl x.1.val.2.2)
  have inj : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,a⟩ ⟨⟨y,hy⟩,b⟩ e
    have p := h x hx y hy
    have k : K.replace x.1 a = K.replace y.1 b := congrArg Prod.fst e
    obtain ⟨c,g⟩ := K.restore k (w.shared p)
    unfold u v at p
    rw [c] at p
    refine Prod.ext (Subtype.ext (Prod.ext c (Prod.ext ?_ ?_))) g
    · exact K.recover hd dl p.1 (congrArg (fun z => z.2.1) e)
    exact K.recover hd dl p.2 (congrArg (fun z => z.2.2) e)
  simpa only [Sample,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective f inj

theorem density (hd : 0 < d) (dl : d ∣ L) (h : w.Flat s d) :
    s.card * d^2 ≤ A.B^8 * 24^d.primeFactors.card * Fintype.card (K.Sample L) := by
  let j := Fintype.card (K.Labels d)
  have hj : 0 < j := Fintype.card_pos
  let C := 24^d.primeFactors.card
  have cap : (d.gcd K.M)^2 ≤ A.B^8 * (C*j) := calc
    _ ≤ (A.B^4*K.Gd d)^2 := Nat.pow_le_pow_left K.active _
    _ = A.B^8*(K.Gd d)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (K.capacity hd)
  apply Nat.le_of_mul_le_mul_right _ hj
  calc
    _ = s.card * j * d^2 := by ring
    _ ≤ Fintype.card K.Base * ((L/K.S d)*(L/K.S d)) * d^2 :=
      Nat.mul_le_mul_right _ (w.flat_count s hd dl h)
    _ = Fintype.card K.Base * (L/K.S d * d)^2 := by ring
    _ = Fintype.card (K.Sample L) * (d.gcd K.M)^2 := by
      rw [K.digit_mul dl]
      simp only [Sample,Fintype.card_prod,Fintype.card_fin]
      ring
    _ ≤ Fintype.card (K.Sample L) * (A.B^8 * (C*j)) := Nat.mul_le_mul_left _ cap
    _ = _ := by unfold C; ring

#print axioms density

end Pack.Plan

end Draw

end ThreeCubesResearch.QC

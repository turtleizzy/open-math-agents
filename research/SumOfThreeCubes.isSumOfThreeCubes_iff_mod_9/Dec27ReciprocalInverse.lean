import Dec27ReciprocalTurns

/-! The inverse turn misses both classes of valuation one at 3. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn
open Compression

private def Pair9 (u : ZMod 9) : Prop := u=0 ∨ u=1 ∨ u= -1 ∨ u=2 ∨ u= -2

private instance (u : ZMod 9) : Decidable (Pair9 u) := by unfold Pair9;infer_instance

private theorem cube9 (x : ZMod 9) : x^3=0 ∨ x^3=1 ∨ x^3= -1 := by
  revert x
  decide

private theorem pair (u v w : ℤ) (he : v^3+w^3=u) : Pair9 u := by
  rw [←he,Int.cast_add,Int.cast_pow,Int.cast_pow]
  rcases cube9 v with h|h|h <;> rcases cube9 w with g|g|g <;> rw [h,g] <;> decide

private theorem pair_mul (u t q v w : ℤ) (hq : (q:ZMod 9)^3≠0) (he : v^3+w^3=u*(t*q)^3) :
    Pair9 ((u:ZMod 9)*t^3) := by
  have h := pair _ _ _ he
  rw [Int.cast_mul,Int.cast_pow,Int.cast_mul,mul_pow,←mul_assoc] at h
  rcases (cube9 q).resolve_left hq with g|g
  · rwa [g,mul_one] at h
  · rw [g,mul_neg_one] at h
    exact (by decide : ∀ a, Pair9 (-a) → Pair9 a) _ h

set_option maxHeartbeats 500000 in
private theorem clash (m k : ZMod 9) (hm : 3*m=3 ∨ 3*m=6)
    (hs : Pair9 ((3*m-(m*k)^3)*(1-k*(m*k)^2)^3))
    (ht : Pair9 ((3*m-(m*k)^3)^2*(k*(m*k))^3)) : False := by
  revert m k
  decide

theorem impossible (m k p q f w : ℤ)
    (hm : ((3*m:ℤ):ZMod 9)=3 ∨ ((3*m:ℤ):ZMod 9)=6)
    (hp : IsCoprime p q) :
    let z := m*k
    let y := k*z^2
    ¬test (3*m-z^3) (z*(y-2)) (1-y) (k*z) p q f w := by
  intro z y h
  let d := 3*m-z^3
  have hv := h.divisors hp
  have e : 3*m=z^3+d := by unfold d;ring
  have hq : (q:ZMod 9)^3≠0 := by
    obtain ⟨b,hb⟩ := hv.2
    rw [(inverse_denominator e (k:=k) (by unfold z;ring) (y:=y) rfl).1] at hb
    have hj := congrArg (fun a : ℤ => (a:ZMod 9)) hb
    push_cast at hj
    intro h0
    have hx : (1+3*(y:ZMod 9)^2)^3≠0 := by
      have hu : ∀ a : ZMod 9, (1+3*a^2)^3≠0 := by decide
      exact hu _
    exact hx (by rw [hj,mul_pow,h0,zero_mul])
  have he : (f+p*H (k*z) (1-y) d)^3+w^3=d^2*(k*z*q)^3 := by
    have hx := h.2.2.1
    have hf := h.2.2.2.1
    unfold d H
    unfold K J H at hx
    linear_combination hf+((3*m-z^3)*(k*z)^3-(1-y)^3)*hx
  have h1 := pair_mul _ _ _ _ _ hq h.2.2.2.1
  have h2 := pair_mul _ _ _ _ _ hq he
  unfold d at h2
  unfold y at h1
  unfold z at h1 h2
  push_cast at h1 h2 hm
  exact clash m k hm h1 h2

#print axioms impossible
end ThreeCubesResearch.ReciprocalPlane.Turn

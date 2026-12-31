import Dec30HABandMenu
import Dec30HAPortPair

/-! A complementary pair already achieves all the required height bounds except for possible quadratic growth of its second row on some progressions. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Band

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}
open Port
variable {R G N H s u h : ℕ} {w z' : ℤ}


variable {S : ℕ → Vec}

theorem mild_cost (cp : 0 < C) (ep : 0 < E) (qp : 0 < q) (bp : 0 < B) (b : B ≤ q)
    (h : sz X ≤ C*q*B.sqrt) (v : (E*(1+C))^2 < (q:ℤ)) :
    E*(1+sz X) < (q:ℤ)^2 := by
  have w : (B.sqrt:ℤ)^2 ≤ (q:ℤ) := by exact_mod_cast (Nat.sqrt_le' B).trans b
  have p : 0 < (B.sqrt:ℤ) := by exact_mod_cast Nat.sqrt_pos.mpr bp
  have y : 1 ≤ (q:ℤ)*B.sqrt := (show 0 < (q:ℤ)*B.sqrt by positivity)
  have a : E*(1+C)*B.sqrt < (q:ℤ) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,sq (q:ℤ)]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos v w (by positivity) (by positivity)
  calc
    _ ≤ E*(q*B.sqrt+C*q*B.sqrt) := mul_le_mul_of_nonneg_left (add_le_add y h) ep.le
    _ = E*(1+C)*B.sqrt*q := by ring
    _ < (q:ℤ)^2 := by rw [sq]; exact mul_lt_mul_of_pos_right a (by positivity)

theorem first_mild (f : ChordPair n D C T S) : Mild n T := by
  intro B M bp mp E ep
  let t := ((E*(1+C))^2).natAbs
  let q := (1+M*t)*B
  have a := Nat.le_mul_of_pos_left t mp
  have b := Nat.le_mul_of_pos_right (1+M*t) bp
  have h : (E*(1+C))^2 ≤ (t:ℤ) := by unfold t;rw [Int.natCast_natAbs]; exact le_abs_self _
  have c : (E*(1+C))^2 < (q:ℤ) := by omega
  have p : 0 < q := by omega
  obtain ⟨g,Q,k⟩ := cut D p
  have z : Q ≤ q := k.eq ▸ Nat.le_mul_of_pos_left Q k.gp
  exact ⟨t,T q,⟨fun _ => by simp [q],f.first.precise q p⟩,
    mild_cost f.pos ep p k.bp z (f.data q g Q k).2.1 c⟩

theorem covered (qp : 0 < q) (cp : 0 < C) (e : sz X^3 ≤ C^3*(q:ℤ)^4) (R : ℕ) :
    sz X^(18*R) ≤ ((C.natAbs^(18*R):ℕ):ℤ)*(q:ℤ)^(24*R+1) := by
  rw [Nat.cast_pow,Int.natCast_natAbs,abs_of_pos cp]
  have h := pow_le_pow_left₀ (pow_nonneg (sz_nonneg X) _) e (6*R)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,show 3*(6*R)=18*R by omega,
    show 4*(6*R)=24*R by omega] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast qp)
    (by omega)) (by positivity))

theorem full_two (f : ChordPair n D C T S) (R : ℕ) :
    Covers n (both T S) 2 R := by
  refine ⟨C.natAbs^(18*R),Nat.pow_pos (Int.natAbs_pos.mpr f.pos.ne'),
    fun _ => ⟨∅,by simp,?_⟩⟩
  intro q qp _ _
  by_cases e : FirstRegion D q
  · exact ⟨0,by decide,T q,⟨fun _ => by simp [both],f.first.precise q qp⟩,
      covered qp f.pos ((f.sizes qp).1 e) _⟩
  exact ⟨1,by decide,S q,⟨fun _ => by simp [both],f.second.precise q qp⟩,
    covered qp f.pos ((f.sizes qp).2 e) _⟩

#print axioms first_mild
#print axioms full_two

end Band

end
end ThreeCubesResearch.HA

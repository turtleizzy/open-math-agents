import FirstPathGridData
import UniformFirstPath
import Mathlib.Tactic.ComputeDegree

/-! Degree bounds in the variable n for the integral model at t=1. -/
namespace ThreeCubesResearch.FirstPathGridDegree
open Polynomial CubicPath UniformFirstPath UniformProjection FirstPathGridData
private abbrev R := ℤ[X]
private abbrev Bounded (P : Point R) (d : ℕ) := ∀ i, (P i).natDegree≤d

private theorem product {x y : R} {a b : ℕ} (hx : x.natDegree≤a) (hy : y.natDegree≤b) :
    (x*y).natDegree≤a+b := natDegree_mul_le.trans (Nat.add_le_add hx hy)

private theorem add {x y : R} {a : ℕ} (hx : x.natDegree≤a) (hy : y.natDegree≤a) :
    (x+y).natDegree≤a := (natDegree_add_le _ _).trans (max_le hx hy)

private theorem sub {x y : R} {a : ℕ} (hx : x.natDegree≤a) (hy : y.natDegree≤a) :
    (x-y).natDegree≤a := (natDegree_sub_le _ _).trans (max_le hx hy)

private theorem constant {x : R} {d : ℕ} (b : ℤ) (hx : x.natDegree≤d) :
    (C b*x).natDegree≤d := (natDegree_C_mul_le ..).trans hx

private theorem numerator {P Q : Point R} {d e : ℕ} (h : Bounded P d) (k : Bounded Q e) :
    (P 0^2*Q 0+P 1^2*Q 1+P 2^2*Q 2).natDegree≤2*d+e := by
  have hp (i : Fin 4) := product (natDegree_pow_le_of_le 2 (h i)) (k i)
  exact add (add (hp 0) (hp 1)) (hp 2)

private theorem with_x {P Q : Point R} {d e : ℕ} (h : Bounded P d) (k : Bounded Q e) :
    (mix X P Q).natDegree≤1+2*d+e := by
  apply sub
  · exact (numerator h k).trans (by omega)
  · exact product (product (by simp : (X:R).natDegree≤1) (natDegree_pow_le_of_le 2 (h 3))) (k 3)

private theorem chord_bound {P Q : Point R} {d : ℕ} (h : Bounded P d) (k : Bounded Q d) :
    Bounded (chord X P Q) (4*d+1) := by
  intro i
  apply sub
  · exact (product (with_x k h) (h i)).trans (by omega)
  · exact (product (with_x h k) (k i)).trans (by omega)

private theorem tangent_bound {P : Point R} {d : ℕ} (b : ℤ) (hp : Bounded P d) :
    Bounded (tanAt X P (C b)) (7*d) := by
  let u : Point R := ![-C b*P 1^2-P 2^2,C b*P 0^2,P 0^2,0]
  have hu : Bounded u (2*d) := by
    intro i
    fin_cases i
    · change (-C b*P 1^2-P 2^2).natDegree≤_
      apply sub
      · simpa only [map_neg] using constant (-b) (natDegree_pow_le_of_le 2 (hp 1))
      · exact natDegree_pow_le_of_le 2 (hp 2)
    · exact constant b (natDegree_pow_le_of_le 2 (hp 0))
    · exact natDegree_pow_le_of_le 2 (hp 0)
    · simp [u]
  have co (Q : Point R) {e : ℕ} (hq : Bounded Q e) :
      (mix X u Q).natDegree≤2*(2*d)+e := by
    simpa [mix,show u 3=0 by rfl] using numerator hu hq
  intro i
  change (mix X u u*P i-3*mix X u P*u i).natDegree≤_
  apply sub
  · exact (product (co u hu) (hp i)).trans (by omega)
  · have e := product (constant 3 (co P hp)) (hu i)
    rw [map_ofNat] at e
    exact e.trans (by omega)

private theorem seed_degree (j : Fin 14) (c : ℤ) :
    Bounded (seedAt X (seedIndex j) (C c:R)) 17 := by
  have sizes : ∀ (a : Fin 14) (i : Fin 4), (coeffs (seedIndex a) i).length ≤ 17 := by decide
  have hb : (X*(C c:R)^3).natDegree≤1 := by compute_degree!
  have aux (cs : List ℤ) (a : R) :
      (cs.foldl (fun (z:R) (k:ℤ) => z*(X*(C c)^3)+(k:R)) a).natDegree≤a.natDegree+cs.length := by
    induction cs generalizing a with
    | nil => simp
    | cons h cs ih =>
      have hh : (a*(X*(C c)^3)+(h:R)).natDegree≤a.natDegree+1 := by
        apply add (product le_rfl hb)
        simp
      exact (ih _).trans (by simp only [List.length_cons]; omega)
  intro i
  have he := aux (coeffs (seedIndex j) i) 0
  simp only [natDegree_zero,zero_add] at he
  by_cases hi : i=3
  · simp only [seedAt,if_pos hi]
    rw [mul_comm]
    exact constant c (he.trans (sizes j i))
  · simpa only [seedAt,if_neg hi,mul_one] using he.trans (sizes j i)

private theorem bRich : Bounded (richAt X (1:R)) 17 := by
  intro i
  fin_cases i <;> simp [richAt] <;> compute_degree!

set_option maxHeartbeats 2200000 in
/-- The bound is uniform over coordinates. -/
theorem degrees (j : Fin 14) : Bounded (actual (X:R) j 1) (bound j) := by
  let r := seedAt (X:R) (seedIndex j) (1:R)
  have hr : Bounded r 17 := by simpa [r] using seed_degree j 1
  let v := seedAt (X:R) (seedIndex j) ((chordScale j:R)*1)
  have hv : Bounded v 17 := by
    simpa [v,Polynomial.C_eq_intCast] using seed_degree j (chordScale j)
  let q : Point R := if j=8 then ![v 1,v 2,v 0,v 3] else ![v 0,v 2,v 1,v 3]
  have hq : Bounded q 17 := by
    intro i
    by_cases hj : j=8 <;> fin_cases i <;> simp [q,hj] <;> exact hv _
  let p := if seedIndex j=0 then richAt (X:R) 1 else r
  have hp : Bounded p 17 := by dsimp only [p]; split <;> first | exact bRich | exact hr
  have arithmetic : ∀ j : Fin 14,
      (if seedIndex j=6 then 69 else if tangents j=2 then 833 else if tangents j=1 then 119 else 17)
       =bound j := by decide
  rw [←arithmetic j]
  change Bounded (if seedIndex j=6 then chord X p q else if tangents j=2 then
    tanAt X (tanAt X p 1) 28 else if tangents j=1 then tanAt X p 1 else p) _
  by_cases h6 : seedIndex j=6
  · simpa only [if_pos h6] using chord_bound hp hq
  · simp only [if_neg h6]
    by_cases h2 : tangents j=2
    · simpa only [if_pos h2,map_ofNat,map_one] using tangent_bound 28 (tangent_bound 1 hp)
    · simp only [if_neg h2]
      by_cases h1 : tangents j=1
      · simpa only [if_pos h1,map_one] using tangent_bound 1 hp
      · simpa only [if_neg h1] using hp

#print axioms degrees
end ThreeCubesResearch.FirstPathGridDegree

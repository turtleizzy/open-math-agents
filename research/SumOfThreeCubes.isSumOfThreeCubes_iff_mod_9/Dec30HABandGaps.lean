import Dec30HABandForced

/-! Counting prescribed divisors gives many obstructed moduli. The count exponent approaches one third as the improvement over critical height shrinks. -/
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

variable {P : ℕ → ℕ → Vec} {F : ℕ → Vec → ℤ}


def Gap (n : ℤ) (P : ℕ → ℕ → Vec) (m R q : ℕ) :=
  ∀ i < m, ∀ X, Hit n (P i) q X → (q:ℤ)^(12*R+1) < sz X^(9*R)

theorem Captured.gap (d : a ∣ q) (t : Captured n P m M N R q r)
    (v : r.divisors.card^2 ≤ N) (l : 2 ≤ N) :
    ∃ j, a ∣ j ∧ j ∈ Icc (N^(2*R)) (N^(3*R+1)) ∧ Gap n P m R j := by
  obtain ⟨u,w,p,_,h⟩ := t
  have f : r.divisors.card < (Icc 1 N).card := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    nlinarith
  obtain ⟨b,y,x⟩ := exists_mem_notMem_of_card_lt_card f
  obtain ⟨s,g⟩ := mem_Icc.mp y
  refine ⟨q*b,dvd_mul_of_dvd_left d _,mem_Icc.mpr
    ⟨u.trans (Nat.le_mul_of_pos_right _ s),by rw [pow_succ];exact Nat.mul_le_mul w g⟩,?_⟩
  intro i k X a'
  by_contra! z
  exact x (Nat.mem_divisors.mpr ⟨h b s g i k ⟨X,a',z⟩,p.ne'⟩)

theorem count_gaps (mp : 0 < M) (v : 3*M+1 ≤ N)
    (e : ∀ j ∈ Icc (N^(2*R)) (N^(3*R+1)), j.divisors.card ≤ N)
    (f : ∀ a, Insert M N (k+1) a →
      ∃ j, a ∣ j ∧ j ∈ Icc (N^(2*R)) (N^(3*R+1)) ∧ Gap n P m R j) :
    ∃ S : Finset ℕ, N^k ≤ S.card ∧ ∀ j ∈ S,
      j ∈ Icc (N^(2*R)) (N^(3*R+1)) ∧ Gap n P m R j := by
  let I := Icc (N^(2*R)) (N^(3*R+1))
  let S := I.filter (Gap n P m R)
  have h (j) (y : j ∈ S) := mem_filter.mp y
  refine ⟨S,?_,h⟩
  let a (i : ℕ) := 1+M*(2*N^(k+1)+i)
  have ai : Function.Injective a := by
    intro i j u
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left mp (Nat.add_left_cancel u))
  have np : 0 < N := by omega
  have sub : (range (N^(k+1))).image a ⊆ S.biUnion Nat.divisors := by
    intro b u
    obtain ⟨i,y,rfl⟩ := mem_image.mp u
    obtain ⟨j,d,t,g⟩ := f (a i) (insert_at v mp _ (mem_range.mp y))
    have p := (Nat.pow_pos np).trans_le (mem_Icc.mp t).1
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨t,g⟩,Nat.mem_divisors.mpr ⟨d,p.ne'⟩⟩
  have x := (card_le_card sub).trans
    (card_biUnion_le.trans (sum_le_sum (fun j y => e j (h j y).1)))
  rw [card_image_of_injective _ ai,card_range,sum_const,smul_eq_mul,pow_succ] at x
  exact Nat.le_of_mul_le_mul_right x np

def width (m k : ℕ) := reach m (k+1)

theorem gaps (y : Centered n M p m P) (nc : ∀ z : ℤ, z^3 ≠ n)
    (pr : p.Prime) (mp : 0 < M) (s : 0 < m) (v : ∀ i < m, Gentle n M p (P i)) (k : ℕ) :
    ∃ L : ℕ, ∀ N : ℕ, (∃ j : ℕ, N=p^j) → L ≤ N →
      ∃ S : Finset ℕ, N^k ≤ S.card ∧ ∀ j ∈ S,
        j ∈ Icc (N^(2*width m k)) (N^(3*width m k+1)) ∧ Gap n P m (width m k) j := by
  let R := width m k
  obtain ⟨L,f⟩ := forced y nc pr s mp v
  obtain ⟨L₁,w⟩ := few (3*R+1) 1 (by decide)
  obtain ⟨L₂,z⟩ := few (6*R*m+M) 2 (by decide)
  refine ⟨L+L₁+L₂+3*M+2,?_⟩
  intro N t l
  apply count_gaps mp (by omega)
  · intro j x
    have r := mem_Icc.mp x
    simpa using w N j (by omega) ((Nat.pow_pos (by omega : 0 < N)).trans_le r.1) r.2
  intro a u
  obtain ⟨q,r,d,c⟩ := f N t (by omega) (k+1) a u
  exact c.gap d (z N r (by omega) c.2.2.1 c.2.2.2.1) (by omega)

#print axioms gaps

end Band

end
end ThreeCubesResearch.HA

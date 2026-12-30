import Dec30APRate

/-! Avoid small prime factors of the shift at a fixed positive proportion of the expected rate. -/
namespace ThreeCubesResearch.AP

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open CubeDetect
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {u' : ℤ} {T : List ℤ}

open Sieve

def Sift (L : ℕ) (T : List ℤ) (m : ℤ) (S : Finset ℕ) (p : ℕ) : Prop :=
  Event L T m p ∧ ∀ q ∈ S, ¬ q ∣ p-1

theorem sifted (h : 0< L) (i : 3 ∣ L) (n : 0 ∉ T) (v : Outside T m)
    (a : ∀ q ∈ S, Nat.Prime q ∧ q.Coprime L) :
    Rate (Sift L T m S) (weight T * (2/(3*(L.totient:ℝ)) * ∏ q ∈ S, loss q)) := by
  induction S using Finset.induction_on generalizing L with
  | empty =>
    have e : Sift L T m ∅=Event L T m := by funext p; simp [Sift]
    simpa [e] using progress h i n v
  | @insert q S j ih =>
    obtain ⟨z,y⟩ := a q (mem_insert_self _ _)
    have t : ∀ r ∈ S, Nat.Prime r ∧ r.Coprime L := fun r e => a r (mem_insert_of_mem e)
    have p := ih h i t
    have d : ∀ r ∈ S, Nat.Prime r ∧ r.Coprime (q*L) := by
      intro r e
      obtain ⟨w,u⟩ := t r e
      exact ⟨w,Nat.Coprime.mul_right ((Nat.coprime_primes w z).mpr
        (by rintro rfl;contradiction)) u⟩
    have u := ih (Nat.mul_pos z.pos h) (dvd_mul_of_dvd_right i q) d
    have e : ∀ r, Sift (q*L) T m S r → Sift L T m S r :=
      fun _ x => ⟨⟨⟨x.1.1.1,(dvd_mul_left L q).trans x.1.1.2.1,x.1.1.2.2⟩,x.1.2⟩,x.2⟩
    have w (r : ℕ) : Sift L T m (insert q S) r ↔ Sift L T m S r ∧ ¬Sift (q*L) T m S r := by
      simp only [Sift,Event,Detect,Finset.forall_mem_insert]
      have f : q*L ∣ r-1 ↔ q ∣ r-1 ∧ L ∣ r-1 :=
        ⟨fun x => ⟨(dvd_mul_right q L).trans x,(dvd_mul_left L q).trans x⟩,
          fun x => y.mul_dvd_of_dvd_of_dvd x.1 x.2⟩
      rw [f]
      tauto
    apply (p.sub u e w).same rfl
    rw [coefficient h z y,prod_insert j]
    ring

#print axioms sifted
end

end ThreeCubesResearch.AP

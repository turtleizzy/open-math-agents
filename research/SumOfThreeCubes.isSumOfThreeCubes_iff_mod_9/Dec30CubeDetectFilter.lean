import Dec30CubeDetectProgression
import Dec30SieveLoss

/-! Exclude small prime factors of the shift while detecting the specified noncube. -/
namespace ThreeCubesResearch.CubeDetect

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open Sieve
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

def Clean (L : ℕ) (m : ℤ) (S : Finset ℕ) (p : ℕ) :=
  Detect L m p ∧ ∀ q ∈ S, ¬ q ∣ p-1

theorem coefficient (h : 0< L) (a : Nat.Prime q) (b : q.Coprime L) (S : Finset ℕ) :
    2/(3*((q*L).totient:ℝ)) * (∏ r ∈ S, loss r) =
      2/(3*(L.totient:ℝ)) * (∏ r ∈ S, loss r) * (1-loss q) := by
  have e : (1:ℝ)< q := by exact_mod_cast a.one_lt
  have r : 0<(q:ℝ)-1 := by linarith
  have l : (0:ℝ)< L.totient := by exact_mod_cast Nat.totient_pos.mpr h
  rw [Nat.totient_mul b,Nat.totient_prime a,Nat.cast_mul,Nat.cast_sub a.one_le,Nat.cast_one]
  unfold loss
  field_simp
  ring

theorem filtered (h : 0< L) (i : 3 ∣ L) (v : Noncube m)
    (a : ∀ q ∈ S, Nat.Prime q ∧ q.Coprime L) :
    Rate (Clean L m S) (2/(3*(L.totient:ℝ)) * ∏ q ∈ S, loss q) := by
  induction S using Finset.induction_on generalizing L with
  | empty =>
    have e : Clean L m ∅=Detect L m := by funext p; simp [Clean]
    simpa [e] using progression h i v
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
    have e : ∀ r, Clean (q*L) m S r → Clean L m S r :=
      fun _ x => ⟨⟨x.1.1,(dvd_mul_left L q).trans x.1.2.1,x.1.2.2⟩,x.2⟩
    have w (r : ℕ) : Clean L m (insert q S) r ↔ Clean L m S r ∧ ¬Clean (q*L) m S r := by
      simp only [Clean,Detect,Finset.forall_mem_insert]
      have f : q*L ∣ r-1 ↔ q ∣ r-1 ∧ L ∣ r-1 :=
        ⟨fun x => ⟨(dvd_mul_right q L).trans x,(dvd_mul_left L q).trans x⟩,
          fun x => y.mul_dvd_of_dvd_of_dvd x.1 x.2⟩
      rw [f]
      tauto
    apply (p.sub u e w).same rfl
    rw [coefficient h z y,prod_insert j]
    ring

#print axioms filtered
end

end ThreeCubesResearch.CubeDetect

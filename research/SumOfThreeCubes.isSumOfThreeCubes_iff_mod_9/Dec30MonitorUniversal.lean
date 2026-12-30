import Dec30MonitorCriterion

/-! One sequence simultaneously characterizes admissibility by finite interpolation and representation by fixed rows. -/
namespace ThreeCubesResearch.Monitor

open Finset PellGrid CubeDetect NX.Toric
open scoped Classical

set_option maxHeartbeats 1800000

variable {p B j : ℕ} {n m : ℤ} {P : Test}

open PellGrid.Seed

variable {f : ℕ → ℕ} {s : Seed n P} {S : Finset ℕ}

def Interpolate (f : ℕ → ℕ) (n : ℤ) : Prop :=
  ∃ (z : ℤ) (k : ℕ), n ∣ z-1 ∧ IsCoprime z (3*n) ∧ (¬Twelve n → z=1) ∧
   ∀ S : Finset ℕ, (↑S : Set ℕ) ⊆ tail f k →
    ∀ t : ℕ → ℤ, (∀ p ∈ S, (t p:ZMod p)≠0) →
      ∀ bad : Finset ℚ, Grid n (fun a b c d => Scaled (3*n) z a b c d ∧
        Checks S t a b c d ∧ More S t a b c d ∧ Free bad a c)

theorem interpolate_iff (r : Universal f) (z : n≠0) :
    Interpolate f n ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := by
  constructor
  · rintro ⟨w,k,i,u,h,a⟩
    apply (PellGrid.criterion z).mp
    exact ⟨w,i,u,h,tail f k,r.infinite k,fun _ b => r.primes b,a⟩
  intro h
  obtain ⟨w,i,u,b,s,_⟩ := level z h
  have g := scaled_stable (n:=3*n) (dvd_mul_right _ _) (by omega) w
  exact ⟨w,bound s,i,u,b,fun _ j => grid (s:=s) r g j⟩

theorem uniform :
    ∃ f : ℕ → ℕ, Universal f ∧
      (∀ n : ℤ, n≠0 → (Interpolate f n ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))) ∧
      (∀ n : ℤ, Complete f n ↔ ∃ x y z : ℤ, x^3+y^3+z^3=n) := by
  obtain ⟨f,r⟩ := universal_exists
  exact ⟨f,r,fun _ => interpolate_iff r,criterion r⟩

theorem remaining (r : Universal f) :
    (∀ n : ℤ, (∃ x y z : ℤ, x^3+y^3+z^3=n) ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) ↔
    (∀ n : ℤ, n≠0 → (Complete f n ↔ Interpolate f n)) := by
  constructor
  · intro h n z
    rw [criterion r,interpolate_iff r z,h]
  intro h n
  by_cases z : n=0
  · subst n
    exact ⟨fun _ => by decide,fun _ => ⟨0,0,0,by norm_num⟩⟩
  rw [← criterion r,←interpolate_iff r z,h n z]

#print Interpolate
#print axioms uniform
#print axioms remaining

end ThreeCubesResearch.Monitor

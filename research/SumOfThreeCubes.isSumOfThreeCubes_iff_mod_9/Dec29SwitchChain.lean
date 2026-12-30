import Dec29SwitchRigid
import Dec29SwitchDrop

/-! A sequence of parallel directions cannot satisfy the lower bound along a prime power tower. -/
namespace ThreeCubesResearch.Switch

open Stride RootBarrier

variable {n D : ℤ} {A : Vec} {E p b a : ℕ} {T : ℕ → Vec}
  {w : ℕ → ℕ} {r s : ℕ → ℤ}

theorem parallel_from (N : ℕ) (nz : ∀ k, r k≠0 ∨ s k≠0)
    (step : ∀ k, N≤ k → r k*s (k+1)=s k*r (k+1)) :
    ∀ k, N≤ k → r N*s k=s N*r k := by
  intro k l
  induction k, l using Nat.le_induction with
  | base => exact mul_comm _ _
  | succ k l ih => exact trans_line ih (step k l) (nz k)

theorem rigid_conflict (f : Fixed n D A E T) (hp : p.Prime) (eb : b=p^a)
    (bp : 1< b) (N : ℕ) (up : ∀ k, 0< w k) (dv : ∀ k, (b^k)^592510∣w k)
    (nz : ∀ k, r k≠0 ∨ s k≠0)
    (lat : ∀ k, Lattice A (T (w k)) ((b^k)^592510) (r k) (s k))
    (l : ∀ k, |r k|≤↑((b^k)^296255:ℕ)) (u : ∀ k, |s k|≤↑((b^k)^296255:ℕ))
    (step : ∀ k, N≤ k → r k*s (k+1)=s k*r (k+1))
    {L : ℤ} (rig : ∀ k, N≤ k → Rigid A (T (w k)) (b^k) L) : False := by
  let h := N+(b^N)^296255
  have nh : N≤ h := Nat.le_add_right _ _
  have near : (b^N)^296255 ≤ b^h := (Nat.le_add_left _ _).trans (Nat.lt_pow_self bp).le
  let B := (b^h)^592510
  have v : B=p^((a*h)*592510) := by unfold B;rw [eb,←pow_mul,←pow_mul,mul_assoc a h]
  have x : (b^(h+h))^296255=B := by
    unfold B
    rw [pow_add,mul_pow,←pow_add]
  have y : (b^(h+h))^592510=B*B := by unfold B;rw [pow_add,mul_pow]
  have h2 := lat (h+h)
  rw [y] at h2
  have lr := l (h+h)
  have ur := u (h+h)
  rw [x] at lr ur
  have z := h2.half hp v (nz _) lr ur (parallel_from N nz step _ (by omega))
  have a : B∣w (h+h) := (dvd_mul_right B B).trans (by rw [←y];exact dv _)
  have small := Lattice.down f (by unfold B;positivity) (up _) (up h) z
    (dvd_refl B) a (dv h)
  have q := Int.ofNat_le.mpr near
  exact (rig h nh).far (nz N) ((l N).trans q) ((u N).trans q) small

#print axioms parallel_from
#print axioms rigid_conflict

end ThreeCubesResearch.Switch

import Dec31ACPole

/-! Finite recovery from common congruences and a second batch chosen at one prime. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

open FX.Mesh
variable {p q r h b₀ : ℕ} {U : Vec}

/-- After the first, shared data, each prime can be answered independently. -/
def Answers (R n : ℤ) (s : ℕ) (X : Vec) :=
  ∀ p : ℕ, p.Prime → (p:ℤ) ≤ R^300 → ∃ k Y W a, Test R n s X (p^k) Y W a

theorem Center.integral (z : Center R n s X A D)
    (h : 2 ≤ R) (l : R^50303 < (s:ℤ)) (hn : ¬ Represented n)
    (ans : Answers R n s X) (i : Fin 3) : D ∣ A i := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p r hp pd
  by_cases t : r = 0
  · simp [t]
  have dp : (p:ℤ)^r ∣ D := by simpa using Int.natCast_dvd.mpr pd
  have v : p ≤ D.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr z.nz) ((dvd_pow_self p t).trans pd)
  have u : (p:ℤ) ≤ R^300 := le_trans (by simpa using (Int.ofNat_le.mpr v)) z.den
  obtain ⟨k,Y,W,a,f⟩ := ans p hp u
  exact Int.natCast_dvd.mp (by simpa using f.remove z h l hn hp dp i)

theorem solve (h : Small R n P) (l : R^50303 < (s:ℤ))
    (f : Fit n P m X) (pr : Precision m s) (ans : Answers R n s X) : Represented n := by
  by_contra hn
  have a : R^903 < (s:ℤ) := (pow_le_pow_right₀ (by have := h.big;omega : 1 ≤ R)
    (by decide : 903 ≤ (50303:ℕ))).trans_lt l
  obtain ⟨A,D,z⟩ := h.center hn a f pr
  choose Y e using z.integral h.two l hn ans
  apply hn
  refine ⟨Y 0,Y 1,Y 2,mul_left_cancel₀ (pow_ne_zero 3 z.nz) ?_⟩
  have g := z.eqn
  unfold cube at g
  rw [e,e,e] at g
  linear_combination g

#print axioms Center.integral
#print axioms solve

end
end ThreeCubesResearch.AC

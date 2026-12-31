import Dec31ACBand
import Dec31ACStrategy

/-! One common height bound and the residue table on a finite set of moduli. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

open FX.Mesh
variable {p q r h b₀ : ℕ} {U : Vec}

open Finset
open scoped Classical

variable {I : Finset ℕ} {L : ℕ}
  {T F : ℕ → Vec} {a₀ : ℕ → ℤ}

variable {M Y₀ c₀ d₀ k₀ t₀ : ℕ}

variable {J E : Finset ℕ} {S : ℕ → Vec} {b₁ : ℕ}

def quota (n : ℤ) (Y₀ : ℕ) : ℤ := 46656 * (|n| +1) * (Y₀:ℤ)^4

/-- The height and divisibility requirements are imposed only on queried moduli. -/
structure Table (n : ℤ) (Y₀ : ℕ) (J : Finset ℕ) (T : ℕ → Vec) : Prop where
  level : ∀ q ∈ J, (q:ℤ)^2 ∣ cube (T q)-n
  bound : ∀ q ∈ J, quota n Y₀ * sz (T q)^3 < (q:ℤ)^4
  link : ∀ q ∈ J, ∀ r ∈ J, ∀ d : ℕ, d ∣ q → d ∣ r → ∀ i, (d:ℤ) ∣ T q i-T r i

theorem quota_one (p : 1 ≤ Y₀) (n : ℤ) : 1 ≤ quota n Y₀ := by
  have t : (1:ℤ) ≤ Y₀ := by exact_mod_cast p
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by decide) (by have := abs_nonneg n;omega))
    (one_le_pow₀ t)

theorem Table.legal (w : Table n Y₀ J T) (u : q ∈ J) : (q:ℤ) ∣ cube (T q)-n :=
  (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (w.level q u)

theorem Table.short (w : Table n Y₀ J T) (p : 1 ≤ Y₀) (u : q ∈ J) :
    sz (T q)^3 < (q:ℤ)^4 := by
  have := sz_nonneg (T q)
  exact lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) (quota_one p n)) (w.bound q u)

theorem Table.hit (w : Table n Y₀ J T) (e : q*h ∈ J) (z : 0 < h) (t : h ≤ Y₀) :
    Hit n q (T (q*h)) := by
  have g := w.bound _ e
  rw [Nat.cast_mul,mul_pow] at g
  have ht : (0:ℤ) < h := by exact_mod_cast z
  have l : (h:ℤ) ≤ Y₀ := by exact_mod_cast t
  refine ⟨(pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right q h)) 2).trans
    (w.level _ e),?_⟩
  apply lt_of_mul_lt_mul_right _ (pow_pos ht 4).le
  rw [mul_right_comm (46656*|n|)]
  apply lt_of_le_of_lt _ g
  have := sz_nonneg (T (q*h))
  unfold quota
  gcongr
  exact le_add_of_nonneg_right (by decide)

theorem Table.base (w : Table n Y₀ J T) (t : 1 ≤ Y₀) (e : q ∈ J) :
    Hit n q (T q) := by simpa only [mul_one] using w.hit (q:=q) (h:=1) (by simpa) (by decide) t

#print axioms Table.hit

end
end ThreeCubesResearch.AC

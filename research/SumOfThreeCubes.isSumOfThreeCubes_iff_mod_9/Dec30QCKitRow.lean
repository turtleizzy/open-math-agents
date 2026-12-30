import Dec30QCKitBases
import Dec30QCKitUpper
import Dec30QCKitLower

/-! Upper and separation bounds for a compatible row on one support. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

def Row (n : ℤ) (S : Set ℕ) (T : ℕ → Vec) : Prop :=
  (∀ q, Over S q → (q:ℤ)^2 ∣ cube (T q)-n) ∧
    ∀ q r : ℕ, Over S r → q ∣ r → ∀ i, T q i ≡ T r i [ZMOD (q:ℤ)]

def Bounds (C : ℤ) (q : ℕ) (x : Vec) : Prop :=
  sz x^3 ≤ C*(q:ℤ)^4 ∧
    ∀ v : Vec, v ≠ 0 → (q:ℤ) ∣ 3*polar v x → (q:ℤ) ≤ C*sz v^3

def Sharp (C : ℤ) (S : Set ℕ) (T : ℕ → Vec) := ∀ q, Over S q → Bounds C q (T q)

variable {n c C B : ℤ} {q : ℕ} {S : Set ℕ} {T : ℕ → Vec} {x : Vec}

theorem Bounds.mono (h : Bounds C q x) (u : C ≤ B) : Bounds B q x :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right u (by positivity)),fun v nv d =>
    (h.2 v nv d).trans (mul_le_mul_of_nonneg_right u (pow_nonneg (sz_nonneg _) _))⟩

theorem Tracks.pull {R : Rows} {s D t : ℤ} {y : Vec} (h : Tracks R s D q t x)
    (e : ∀ i, y i ≡ x i [ZMOD (q:ℤ)]) : Tracks R s D q t y := by
  intro i
  exact ((((e i).pow 2).mul_left _).trans (Int.modEq_iff_dvd.mpr (h i))).dvd

theorem approximation (b : Branch n c) (hc : ¬∃ z : ℤ, z^3=c) (hq : 0 < q)
    (hit : (q:ℤ)^2 ∣ cube x-n) {t D : ℤ} (ht : (q:ℤ) ∣ t^3-c)
    (unit : IsCoprime (q:ℤ) D) (h : Tracks b.R b.s D q t x) :
    ∃ y, (∀ i, y i ≡ x i [ZMOD (q:ℤ)]) ∧ (q:ℤ)^2 ∣ cube y-n ∧
      Bounds (max (cost b.s c b.R) (gap c b.R)) q y := by
  obtain ⟨y,e,u,r⟩ := h.small unit b.disc_ne b.ns hc hq ht hit
  have g (i) := (Int.modEq_iff_dvd.mpr (e i)).symm
  refine ⟨y,g,u,r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),?_⟩
  intro v nv d
  exact ((h.pull g).sep b.disc_ne hc ht d nv).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (sz_nonneg _) _))

theorem Branch.row (b : Branch n c) (hc : ¬∃ z : ℤ, z^3=c) :
    ∃ (B : ℤ) (T : ℕ → Vec), 0 < B ∧ Row n b.safe T ∧ Sharp B b.safe T := by
  let B := max (cost b.s c b.R) (gap c b.R)
  obtain ⟨P,hP,g⟩ := b.bases
  have chooseAt (q : ℕ) : ∃ y, Over b.safe q →
      (∀ i, y i ≡ P (q^2) i [ZMOD (q:ℤ)]) ∧ (q:ℤ)^2 ∣ cube y-n ∧ Bounds B q y := by
    by_cases hq : Over b.safe q
    · obtain ⟨u,t,D,ht,hd,e⟩ := hP (q^2) (hq.pow 2)
      have d : (q:ℤ) ∣ ((q^2:ℕ):ℤ) := by rw [Nat.cast_pow];exact dvd_pow_self _ (by decide)
      have k : Tracks b.R b.s D q t (P (q^2)) := fun i => dvd_trans d (e i)
      rw [Nat.cast_pow] at u
      obtain ⟨y,hy⟩ := approximation b hc hq.1 u (dvd_trans d ht)
        (hd.of_isCoprime_of_dvd_left d) k
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun e => (hq e).elim⟩
  choose T e using chooseAt
  refine ⟨B,T,(gap_pos _ _).trans_le (le_max_right _ _),
    ⟨fun q h => (e q h).2.1,?_⟩,fun q h => (e q h).2.2⟩
  intro q r hr d i
  have h := g (q^2) (r^2) (hr.pow 2) (pow_dvd_pow_of_dvd d 2) i
  have l : (q:ℤ) ∣ ((q^2:ℕ):ℤ) := by rw [Nat.cast_pow];exact dvd_pow_self _ (by decide)
  exact (((e q (hr.down d)).1 i).trans (h.of_dvd l)).trans
    (((e r hr).1 i).symm.of_dvd (by exact_mod_cast d))

#print axioms Branch.row

end Kit

end ThreeCubesResearch.QC

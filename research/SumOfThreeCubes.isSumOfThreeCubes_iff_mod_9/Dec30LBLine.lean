import Dec29FXRigidScale
import Dec29FXMeshContact

/-! Compatible projective directions and their congruence lattices. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

def near (q : ℕ) (X Y : Vec) : Prop :=
  ∀ i j, (q:ℤ) ∣ X i*Y j-X j*Y i

def along (P : ℕ → Vec) (q : ℕ) (X : Vec) := near q X (P q)

structure Profile (M : ℕ) (P : ℕ → Vec) : Prop where
  pos : 0 < M
  coherent : ∀ q r : ℕ, q ∣ r → 0 < r → ∀ i, P r i ≡ P q i [ZMOD (q:ℤ)]
  unit : ∀ q : ℕ, 0 < q → q.Coprime M → ∃ T, dot T (P q) ≡ 1 [ZMOD (q:ℤ)]

theorem near.multiple (h : near q X Y) {L : Vec} (u : dot L Y ≡ 1 [ZMOD (q:ℤ)]) :
    FX.Mesh.congr q X (dot L X • Y) := by
  intro i
  have j (k) := dvd_mul_of_dvd_right (h i k) (L k)
  have c := dvd_add (dvd_add (j 0) (j 1)) (j 2)
  have e := dvd_add c (dvd_mul_of_dvd_left u.dvd (X i))
  rw [Pi.smul_apply,smul_eq_mul]
  convert e using 1
  all_goals first | rfl | (unfold dot; ring)

theorem near.of_congr (h : FX.Mesh.congr q X (a • Y)) : near q X Y := by
  intro i j
  rw [show X i*Y j-X j*Y i = (X i-(a • Y) i)*Y j - (X j-(a • Y) j)*Y i by
    simp;ring]
  exact dvd_sub (dvd_mul_of_dvd_left (h i) _) (dvd_mul_of_dvd_left (h j) _)

theorem near.change (c : ∀ i, Y i ≡ Z i [ZMOD (q:ℤ)]) :
    near q X Y ↔ near q X Z := by
  have e (i j) :
      X i*Y j-X j*Y i ≡ X i*Z j-X j*Z i [ZMOD (q:ℤ)] :=
    ((c j).mul_left _).sub ((c i).mul_left _)
  simp only [near,←Int.modEq_zero_iff_dvd]
  exact forall_congr' fun i => forall_congr' fun j =>
    ⟨fun h => (e i j).symm.trans h,fun h => (e i j).trans h⟩

theorem along.descend (h : Profile M P) (t : along P q X) (e : d ∣ q) (pq : 0 < q) :
    along P d X :=
  (near.change (h.coherent d q e pq)).mp fun i j =>
    dvd_trans (Int.natCast_dvd_natCast.mpr e) (t i j)

theorem along.combine (h : Profile M P) (u : along P q X) (v : along P d X)
    (e : q.Coprime d) (pq : 0 < q) (pd : 0 < d) : along P (q*d) X := by
  have a := (near.change (X:=X) (h.coherent q (q*d) (dvd_mul_right ..) (Nat.mul_pos pq pd))).mpr u
  have b := (near.change (X:=X) (h.coherent d (q*d) (dvd_mul_left ..) (Nat.mul_pos pq pd))).mpr v
  intro i j
  rw [Nat.cast_mul]
  exact (show IsCoprime (q:ℤ) (d:ℤ) by simpa [Int.isCoprime_iff_nat_coprime] using e).mul_dvd (a i j) (b i j)

#print axioms along.combine

end
end ThreeCubesResearch.LB

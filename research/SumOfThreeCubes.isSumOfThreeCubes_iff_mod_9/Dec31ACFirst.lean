import Dec31ACProduct

/-! Extracting a small affine system from the first collection of hits. -/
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

/-- The base moduli are the elements of I. The product may be arbitrarily large. -/
structure First (R n : ℤ) (I : Finset ℕ) (X : Vec) : Prop where
  big : 16 ≤ R
  small : Cost R 1 n
  many : (R^50303)^4 < (baseProduct I:ℤ)
  free : Squarefree (baseProduct I)
  level : (baseProduct I:ℤ) ∣ cube X-n
  low : ∀ q ∈ I, (8*|n|)^4 ≤ (q:ℤ)
  high : ∀ q ∈ I, (q:ℤ)^2 ≤ R
  hits : ∀ q ∈ I, ∃ Z, Fan n (baseProduct I) X q Z ∧ ∀ i, (q:ℤ) ∣ Z i-X i

def recorded (I : Finset ℕ) (F : ℕ → Vec) (a₀ : ℕ → ℤ) (V : Vec) (d : ℤ) :=
  ∃ q ∈ I, F q = V ∧ a₀ q = d

structure Records (I : Finset ℕ) (X : Vec) (T F : ℕ → Vec) (a₀ : ℕ → ℤ) : Prop where
  note : ∀ q ∈ I, Note (baseProduct I) X q (T q) (F q) (a₀ q)
  close : ∀ q ∈ I, ∀ i, (q:ℤ) ∣ T q i-X i

theorem First.records (h : First R n I X) (hn : n ≠ 0) : ∃ T F a₀, Records I X T F a₀ := by
  classical
  choose! T g using h.hits
  have u (q) (l : q ∈ I) := (g q l).1.note hn (h.low q l) h.free
  choose! F a₀ w using u
  exact ⟨T,F,a₀,w,fun q l => (g q l).2⟩

theorem First.nonempty (h : First R n I X) : I.Nonempty := by
  by_contra d
  have l := h.many
  rw [Finset.not_nonempty_iff_eq_empty.mp d] at l
  have r : (1:ℤ) ≤ R := le_trans (by decide) h.big
  exact l.not_ge (by simpa only [baseProduct,Finset.prod_empty,Nat.cast_one] using
    (one_le_pow₀ (n:=4) (one_le_pow₀ (n:=50303) r)))

theorem Records.small (u : Records I X T F a₀) (h : First R n I X) :
    Small R n (recorded I F a₀) := by
  refine ⟨h.big,h.small,?_,?_,?_⟩
  · obtain ⟨q,e⟩ := h.nonempty
    exact ⟨_,_,⟨q,e,rfl,rfl⟩,(u.note q e).nz⟩
  · rintro _ _ ⟨q,e,rfl,rfl⟩ i
    have t := (coord _ i).trans (u.note q e).le
    have b : (q:ℤ) ≤ (q:ℤ)^2 := by norm_cast;nlinarith
    exact FR.single (t.trans (b.trans (h.high q e)))
  rintro _ _ ⟨q,e,rfl,rfl⟩
  exact FR.single ((u.note q e).charge.trans (h.high q e))

#print axioms First.records
#print axioms Records.small

end
end ThreeCubesResearch.AC

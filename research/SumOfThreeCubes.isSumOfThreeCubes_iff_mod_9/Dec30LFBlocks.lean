import Dec30LFLower

/-! Splicing sharp local rows over an arbitrary partition of the prime numbers. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


open QC.Kit
variable {ι : Type} {κ : ℕ → ι}

def Block (κ : ℕ → ι) (q : ℕ) := ∃ i, Over {p | κ p=i} q

structure Blocks (n C : ℤ) (κ : ℕ → ι) (T : ℕ → Vec) : Prop where
  pos : 0 < C
  row : DyadicCount.Row n T
  bound : ∀ q : ℕ, Block κ q → Bounds C q (T q)

theorem combine (U : ι → ℕ → Vec) (c : 0 < C)
    (r : ∀ i, QC.Kit.Row n {p | κ p=i} (U i))
    (b : ∀ i, Sharp C {p | κ p=i} (U i)) : ∃ T, Blocks n C κ T := by
  have a (i : Fin 3) := assemble (fun p j => U (κ p) (p^j) i)
  choose A hA using a
  let P : ℕ → Vec := fun q i => A i q
  have hit (q : ℕ) (hq : 0 < q) : (q:ℤ) ∣ cube (P q)-n := by
    rw [←Int.modEq_iff_dvd]
    apply merge hq
    intro p m
    have hp := Nat.prime_of_mem_primeFactors m
    have d := (r (κ p)).1 _ (over_prime hp (show p ∈ {l | κ l=κ p} from rfl) (q.factorization p))
    have t := dvd_trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) d
    rw [Nat.cast_pow] at t
    exact (Int.modEq_iff_dvd.mpr t).trans (cube_congr (fun i => (hA i q p m).symm))
  have same (q t : ℕ) (ht : 0 < t) (d : q ∣ t) (i) :
      P q i ≡ P t i [ZMOD (q:ℤ)] := by
    apply (hA i).compat (S:=Set.univ) _ ⟨ht,fun _ _ => trivial⟩ d
    intro p _ hp j k e
    have t := (r (κ p)).2 _ _ (over_prime hp (show p ∈ {l | κ l=κ p} from rfl) k) (pow_dvd_pow _ e) i
    rwa [Nat.cast_pow] at t
  let V (q : ℕ) := if h : Block κ q then U h.choose q else P (q^2)
  have lift (q : ℕ) (hq : 0 < q) (i) : P q i ≡ V q i [ZMOD (q:ℤ)] := by
    unfold V
    split
    · next h =>
      apply merge hq
      intro p m
      have t := (r _).2 _ _ h.choose_spec (Nat.ordProj_dvd q p) i
      rw [Nat.cast_pow] at t
      have e : κ p=h.choose := h.choose_spec.2 p m
      have w := hA i q p m
      dsimp only at w
      rw [e] at w
      exact w.trans t
    exact same _ _ (by positivity) (dvd_pow_self _ (by decide)) i
  refine ⟨V,c,⟨?_,?_⟩,?_⟩
  · intro q t hq ht d i
    exact (((lift q hq i).symm.trans (same q t ht d i)).trans
      ((lift t ht i).of_dvd (Int.natCast_dvd_natCast.mpr d))).dvd
  · intro q hq
    unfold V
    split
    · next h => exact (r _).1 _ h.choose_spec
    simpa using hit (q^2) (pow_pos hq _)
  intro q g
  rw [show V q=U g.choose q from dif_pos g]
  exact b _ q g.choose_spec

#print axioms combine

end
end ThreeCubesResearch.LF

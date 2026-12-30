import Dec30HASeries

/-! A uniform exception count independent of the size or prime support of the tested modulus. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

variable {f : ℕ → Anchor n} {S I : Finset ℕ}

def Fits (D : ℤ) (m r q : ℕ) : Prop := 0 < q ∧ (part D q)^m ≤ q^r

theorem Fits.mul (x : Fits D m r a) (y : Fits D m r b) : Fits D m r (a*b) := by
  refine ⟨Nat.mul_pos x.1 y.1,?_⟩
  rw [part_mul D x.1 y.1,mul_pow,mul_pow]
  exact Nat.mul_le_mul x.2 y.2

theorem fits_one (D : ℤ) (m r : ℕ) : Fits D m r 1 := by simp [Fits,part_one]

theorem fits_closure (h : ∀ a ∈ S, Fits D m r a)
    (u : q ∈ Submonoid.closure (S : Set ℕ)) : Fits D m r q :=
  Submonoid.closure_induction (motive:=fun a _ => Fits D m r a) h
    (fits_one D m r) (fun _ _ _ _ => Fits.mul) u

theorem fits_of_coprime (h : D.natAbs.Coprime q) (p : 0 < q) (m r : ℕ) : Fits D m r q := by
  obtain ⟨j,v⟩ := part_power D p
  have y : part D q = 1 := (Nat.Coprime.of_dvd_left v (h.pow_left j)).eq_one_of_dvd (part_dvd D p)
  refine ⟨p,?_⟩
  rw [y,one_pow]
  exact Nat.pow_pos p

theorem DisjointPoles.limit (h : DisjointPoles f) (p : 0 < q)
    (t : m ≤ r*(k+1)) (bad : ∀ i ∈ I, ¬ Fits (f i).D m r q) :
    I.card ≤ k := by
  by_contra! l
  have a (i) (u : i ∈ I) : q^r < part (f i).D q ^ m :=
    lt_of_not_ge fun e => bad i u ⟨p,e⟩
  have b : (∏ _ ∈ I,q^r) < ∏ i ∈ I,part (f i).D q ^ m :=
    prod_lt_prod_of_nonempty (fun _ _ => Nat.pow_pos p) a (card_pos.mp (by omega))
  rw [prod_const,prod_pow,←pow_mul] at b
  have c : (∏ i ∈ I, part (f i).D q) ≤ q := Nat.le_of_dvd p (h.dvd I p)
  exact b.not_ge ((Nat.pow_le_pow_left c m).trans
    (Nat.pow_le_pow_right p (t.trans (Nat.mul_le_mul_left r l))))

theorem DisjointPoles.exceptional (h : DisjointPoles f) (p : ∀ q ∈ S, 0 < q)
    (I : Finset ℕ) (t : m ≤ r*(k+1)) :
    ∃ B ⊆ I, B.card ≤ S.card*k ∧
      ∀ i ∈ I, i ∉ B → ∀ q ∈ S, Fits (f i).D m r q := by
  let F (q) := I.filter fun i => ¬ Fits (f i).D m r q
  refine ⟨S.biUnion F,?_,?_,?_⟩
  · intro i u
    obtain ⟨q,_,l⟩ := mem_biUnion.mp u
    exact (mem_filter.mp l).1
  · apply card_biUnion_le.trans
    have l : S.card*k = ∑ _ ∈ S,k := by simp
    rw [l]
    exact sum_le_sum fun q y => h.limit (p q y) t (fun _ a => (mem_filter.mp a).2)
  intro i u z q y
  exact of_not_not (fun e => z (mem_biUnion.mpr ⟨q,y,mem_filter.mpr ⟨u,e⟩⟩))

#print axioms fits_closure
#print axioms DisjointPoles.limit
#print axioms DisjointPoles.exceptional

end
end ThreeCubesResearch.HA

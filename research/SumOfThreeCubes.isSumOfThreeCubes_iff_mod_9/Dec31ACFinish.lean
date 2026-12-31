import Dec31ACSizes

/-! All challenges share just one triple at the product of the opening bases. -/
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

theorem Band.later (b : Band n M Y₀ I) (sd : s ∣ baseProduct I)
    (f : ((M:ℤ)^4)^50303 < (s:ℤ)) (lo : ((M:ℤ)^4)^20000 < (q:ℤ))
    (hi : (q:ℤ) ≤ ((M:ℤ)^4)^20300) (w : Table n Y₀ J T) (e : baseProduct I ∈ J)
    (sub : challenge s q ⊆ J) :
    Later ((M:ℤ)^4) n s (T (baseProduct I)) q (T q) (T (q*s)) := by
  have a : q*s ∈ J := sub (by simp [challenge])
  have g : q ∈ J := sub (by simp [challenge])
  have c : children s q ⊆ J := fun t r => sub (by simp [challenge,r])
  have h : 0 < q := by
    have v : (0:ℤ) < q := lt_of_le_of_lt (pow_nonneg (le_trans (by decide) b.big) 20000) lo
    exact_mod_cast v
  have l : 1 ≤ (M:ℤ)^4 := le_trans (by decide) b.big
  exact ⟨⟨w.link _ a _ e s (dvd_mul_left _ _) sd,
      (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left s q)) 2).trans
        (w.level _ a),
      bridge_size b.big f hi (w.short b.cap a)⟩,
    lo,hi.trans (pow_le_pow_right₀ l (by decide)),
    w.fan b.cap h g e sd (ne_zero_of_dvd_ne_zero b.free.ne_zero sd)
      (fun p hp pd => b.smooth _ hp (pd.trans sd)) c,
    w.link _ g _ a q (dvd_refl _) (dvd_mul_right _ _)⟩

def Reply (n : ℤ) (Y₀ : ℕ) (m : ℕ) (X : Vec) (J : Finset ℕ) :=
  ∃ T, Table n Y₀ (insert m J) T ∧ T m=X

theorem Band.again (b : Band n M Y₀ I) (f : Reply n Y₀ (baseProduct I) X (opening I)) :
    First ((M:ℤ)^4) n I X := by
  obtain ⟨T,w,rfl⟩ := f
  rw [insert_eq_of_mem (reference I)] at w
  exact b.first w

theorem Band.finish (b : Band n M Y₀ I)
    (first : First ((M:ℤ)^4) n I X)
    (last : ∀ s : ℕ, s ∣ baseProduct I → ((M:ℤ)^4)^50303 < (s:ℤ) →
      ∀ q : ℕ, ((M:ℤ)^4)^20000 < (q:ℤ) → (q:ℤ) ≤ ((M:ℤ)^4)^20300 →
        IsPrimePow q → Reply n Y₀ (baseProduct I) X (challenge s q)) :
    Represented n := by
  apply Strategy.solve (R:=(M:ℤ)^4) (I:=I) (X:=X)
  refine ⟨first,?_⟩
  intro s d l p hp u
  obtain ⟨k,a,c⟩ := challenge_power b.big hp u
  have z : k ≠ 0 := by
    intro y
    rw [y,pow_zero,Nat.cast_one] at a
    exact a.not_ge (one_le_pow₀ (le_trans (by decide) b.big))
  obtain ⟨T,w,rfl⟩ := last s d l _ a c ⟨p,k,hp.prime,Nat.pos_of_ne_zero z,rfl⟩
  exact ⟨k,_,_,b.later d l a c w (mem_insert_self _ _) (subset_insert _ _)⟩

#print axioms Band.finish

end
end ThreeCubesResearch.AC

import Dec31ACRange

/-! The finite two-batch game has just one opening modulus. No agreement between different plays after this opening is required. -/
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

/-- An answer to one opening modulus followed by any permitted finite list.
The bound k counts the second list only. -/
def Play (n : ℤ) (M Y₀ k : ℕ) : Prop :=
  ∀ m : ℕ, InRange M m → Squarefree m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ Y₀) →
    ∃ X, ∀ J : Finset ℕ, J.card ≤ k → (∀ q ∈ J, InRange M q) → Reply n Y₀ m X J

theorem Band.win (b : Band n M Y₀ I) (cost : (baseProduct I).primeFactors.card+2 ≤ k)
    (g : Play n M Y₀ k) : Represented n := by
  obtain ⟨X,h⟩ := g _ b.reference b.free b.smooth
  apply b.finish (X:=X)
  · apply b.individual
    intro q t j p u
    apply h
    · rw [Finset.card_singleton]
      omega
    intro r e
    rw [Finset.mem_singleton] at e
    subst r
    exact b.opening_range t p u
  intro s sd l q lo hi _
  exact h _ ((challenge_size b.free.ne_zero sd).trans cost)
    (fun _ e => b.challenge_range sd lo hi e)

theorem play_suffices (a : 16 ≤ M) (e : |n| ≤ (M:ℤ)) (g : (8*|n|)^4 ≤ (M:ℤ))
    (p : 1 ≤ Y₀) (u : Y₀ ≤ M) (f : Squarefree s) (l : (M^2)^blocks < s)
    (w : ∀ q : ℕ, q.Prime → q ∣ s → q ≤ Y₀)
    (z : s.primeFactors.card+2 ≤ k) (ans : Play n M Y₀ k) : Represented n := by
  obtain ⟨I,b,d,r⟩ := pack blocks (by omega : 1 ≤ M) f l (fun q h v => (w q h v).trans u)
  have h : Band n M Y₀ I := ⟨a,e,g,p,u,b,r,f.squarefree_of_dvd d,
    fun q h v => w q h (v.trans d)⟩
  exact h.win ((Nat.add_le_add_right (Finset.card_le_card (Nat.primeFactors_mono d f.ne_zero))
    2).trans z) ans

theorem constant_play (p : cube X=n) (l : quota n Y₀ * sz X^3 < (M:ℤ)^4) :
    Play n M Y₀ k := by
  intro m r _ _
  refine ⟨X,fun J _ h => ⟨fun _ => X,⟨?_,?_,?_⟩,rfl⟩⟩
  · intro q _
    simp [p]
  · intro q e
    have u : M ≤ q := by
      rcases mem_insert.mp e with rfl|e
      · exact r.1
      exact (h q e).1
    exact l.trans_le (pow_le_pow_left₀ (by positivity) (by exact_mod_cast u) 4)
  intros
  simp

#print axioms play_suffices
#print axioms constant_play

end
end ThreeCubesResearch.AC

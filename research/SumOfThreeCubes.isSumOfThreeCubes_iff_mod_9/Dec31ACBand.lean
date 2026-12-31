import Dec31ACPack

/-! Explicit scale for a common first batch. -/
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

def blocks : ℕ := 804848

structure Band (n : ℤ) (M Y₀ : ℕ) (I : Finset ℕ) : Prop where
  start : 16 ≤ M
  size : |n| ≤ (M:ℤ)
  heavy : (8*|n|)^4 ≤ (M:ℤ)
  cap : 1 ≤ Y₀
  stop : Y₀ ≤ M
  number : I.card = blocks
  range : ∀ q ∈ I, M < q ∧ q ≤ M^2
  free : Squarefree (baseProduct I)
  smooth : ∀ p : ℕ, p.Prime → p ∣ baseProduct I → p ≤ Y₀

theorem band_of_product (a : 16 ≤ M) (e : |n| ≤ (M:ℤ)) (g : (8*|n|)^4 ≤ (M:ℤ))
    (p : 1 ≤ Y₀) (u : Y₀ ≤ M) (f : Squarefree s) (l : (M^2)^blocks < s)
    (w : ∀ q : ℕ, q.Prime → q ∣ s → q ≤ Y₀) : ∃ I, Band n M Y₀ I := by
  obtain ⟨I,k,d,b⟩ := pack blocks (by omega : 1 ≤ M) f l (fun q h v => (w q h v).trans u)
  exact ⟨I,a,e,g,p,u,k,b,f.squarefree_of_dvd d,fun q h v => w q h (v.trans d)⟩

theorem Band.mass (b : Band n M Y₀ I) :
    M^blocks < baseProduct I ∧ baseProduct I ≤ M^(2*blocks) := by
  have s : I.Nonempty := Finset.card_pos.mp (b.number.symm ▸ (by decide : 0 < blocks))
  have t := b.start
  have lo := Finset.prod_lt_prod_of_nonempty (f:=fun _ => M) (g:=fun q => q)
    (fun q _ => by omega) (fun q c => (b.range q c).1) s
  have hi := Finset.prod_le_prod' (f:=fun q => q) (g:=fun _ => M^2) (s:=I)
    (fun q c => (b.range q c).2)
  rw [prod_const,b.number] at lo
  rw [prod_const,b.number,←pow_mul] at hi
  exact ⟨lo,hi⟩

theorem Band.big (b : Band n M Y₀ I) : 16 ≤ (M:ℤ)^4 := by
  have s : (16:ℤ) ≤ M := by exact_mod_cast b.start
  exact s.trans (le_self_pow₀ (by omega) (by decide))

theorem Band.large (b : Band n M Y₀ I) :
    (((M:ℤ)^4)^50303)^4 < (baseProduct I:ℤ) := by
  rw [←pow_mul,←pow_mul,show (4:ℕ)*50303*4=blocks from rfl]
  exact_mod_cast b.mass.1

#print axioms band_of_product
#print axioms Band.large

end
end ThreeCubesResearch.AC

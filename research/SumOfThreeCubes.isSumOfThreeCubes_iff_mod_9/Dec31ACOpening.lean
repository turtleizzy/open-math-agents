import Dec31ACTable

/-! The explicit opening queries give the common data for all subsequent choices. -/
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

def children (s q : ℕ) : Finset ℕ := s.primeFactors.image (fun p => q*p)

def opening (I : Finset ℕ) : Finset ℕ :=
  insert (baseProduct I) (I ∪ I.biUnion (children (baseProduct I)))

def challenge (s q : ℕ) : Finset ℕ :=
  insert (q*s) (insert q (children s q))

theorem reference (I : Finset ℕ) : baseProduct I ∈ opening I := by simp [opening]

theorem Table.fan (w : Table n Y₀ J T) (t : 1 ≤ Y₀) (p : 0 < q)
    (e : q ∈ J) (g : r ∈ J) (d : s ∣ r) (h : s ≠ 0)
    (f : ∀ a : ℕ, a.Prime → a ∣ s → a ≤ Y₀)
    (u : children s q ⊆ J) : Fan n s (T r) q (T q) := by
  refine ⟨p,w.base t e,?_⟩
  intro a ha ad
  have c : q*a ∈ J := u (Finset.mem_image.mpr ⟨a,Nat.mem_primeFactors.mpr ⟨ha,ad,h⟩,rfl⟩)
  exact ⟨T (q*a),w.hit c ha.pos (f a ha ad),
    w.link _ c _ e q (dvd_mul_right _ _) (dvd_refl _),
    w.link _ c _ g a (dvd_mul_left _ _) (ad.trans d)⟩

theorem Band.first (b : Band n M Y₀ I) (w : Table n Y₀ (opening I) T) :
    First ((M:ℤ)^4) n I (T (baseProduct I)) := by
  have g : (16:ℤ) ≤ M := by exact_mod_cast b.start
  refine ⟨b.big,FR.single (b.size.trans (le_self_pow₀ (by omega) (by decide))),b.large,
    b.free,w.legal (reference I),fun q e => b.heavy.trans (by exact_mod_cast (b.range q e).1.le),
    ?_,?_⟩
  · intro q e
    have t := Nat.pow_le_pow_left (b.range q e).2 2
    rw [←pow_mul] at t
    exact_mod_cast t
  intro q e
  have z : q ∈ opening I := mem_insert_of_mem (mem_union_left _ e)
  have d : q ∣ baseProduct I := Finset.dvd_prod_of_mem (fun a => a) e
  refine ⟨T q,w.fan b.cap ((Nat.zero_le _).trans_lt (b.range q e).1) z (reference I)
    (dvd_refl _) b.free.ne_zero b.smooth ?_,
    w.link _ z _ (reference I) _ (dvd_refl _) d⟩
  intro l hl
  exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨q,e,hl⟩))

#print axioms Band.first

end
end ThreeCubesResearch.AC

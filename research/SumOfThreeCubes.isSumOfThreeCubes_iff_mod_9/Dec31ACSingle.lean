import Dec31ACFinish

/-! The opening tests can be made individually after the choice at the common modulus. -/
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

def SmallQuery (n : ℤ) (Y₀ m : ℕ) (X : Vec) (q : ℕ) :=
  Reply n Y₀ m X {q}

theorem SmallQuery.read (e : SmallQuery n Y₀ m X (q*h)) (p : 0 < h)
    (t : h ≤ Y₀) :
    ∃ Z, Hit n q Z ∧ ∀ d : ℕ, d ∣ q*h → d ∣ m → ∀ i, (d:ℤ) ∣ Z i-X i := by
  obtain ⟨T,f,rfl⟩ := e
  have a : q*h ∈ insert m ({q*h} : Finset ℕ) := by simp
  exact ⟨_,f.hit a p t,f.link _ a m (mem_insert_self _ _)⟩

theorem SmallQuery.reference (e : SmallQuery n Y₀ m X q) : (m:ℤ) ∣ cube X-n := by
  obtain ⟨T,f,rfl⟩ := e
  exact f.legal (mem_insert_self _ _)

theorem Band.individual (b : Band n M Y₀ I)
    (e : ∀ q ∈ I, ∀ h, 0 < h → h ≤ Y₀ → SmallQuery n Y₀ (baseProduct I) X (q*h)) :
    First ((M:ℤ)^4) n I X := by
  have g : (16:ℤ) ≤ M := by exact_mod_cast b.start
  obtain ⟨r,tr⟩ := Finset.card_pos.mp
    (b.number.symm ▸ (by decide : 0 < blocks) : 0 < I.card)
  refine ⟨b.big,FR.single (b.size.trans (le_self_pow₀ (by omega) (by decide))),b.large,
    b.free,(e r tr 1 (by decide) b.cap).reference,fun q c =>
      b.heavy.trans (by exact_mod_cast (b.range q c).1.le),?_,?_⟩
  · intro q c
    have t := Nat.pow_le_pow_left (b.range q c).2 2
    rw [←pow_mul] at t
    exact_mod_cast t
  intro q c
  obtain ⟨Z,z,k⟩ := (e q c 1 (by decide) b.cap).read (q:=q) (h:=1) (by decide) b.cap
  have d : q ∣ baseProduct I := Finset.dvd_prod_of_mem (fun a => a) c
  have a := k q (dvd_mul_right _ _) d
  refine ⟨Z,⟨((Nat.zero_le _).trans_lt (b.range q c).1),z,?_⟩,a⟩
  intro p hp pd
  have u := b.smooth p hp pd
  obtain ⟨Y,y,v⟩ := (e q c p hp.pos u).read (q:=q) (h:=p) hp.pos u
  refine ⟨Y,y,?_,v p (dvd_mul_left _ _) pd⟩
  intro i
  simpa only [sub_sub_sub_cancel_right] using dvd_sub (v q (dvd_mul_right _ _) d i) (a i)

#print axioms Band.individual

end
end ThreeCubesResearch.AC

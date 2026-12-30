import Dec30SCritFrame

/-! Switching on either side of the lattice using the same finite cube. -/
namespace ThreeCubesResearch.SCrit
open Stride FX.Mesh Finset _root_.ThreeCubesResearch.SCrit.Count
open scoped Classical

variable {P u v : Vec} {m g H : ℤ} {S x t : Bits} {b : Sizes}

theorem Frame.ray_weak (a : Frame P m S b g H) (hx : x ⊆ S) (ht : t ⊆ S)
    (d : Disjoint x t) (k : #t=b.t)
    (f : Gap (Ray P (modulus m (x ∪ t))) u g)
    (miss : ∀ p ∈ t, ¬ Match (Ray P) m u p) :
    Large P (modulus m x) H := by
  have h := a.prim (union_subset hx ht)
  rw [modulus_up m d] at f h
  obtain ⟨v,rfl⟩ := (ray_system _).all_miss (a.primes.sub ht) f.mem miss
  exact SCrit.ray_weak (a.pos hx) (a.primes.sub ht).pos a.high
    (a.weak t ht k) h f.toFirst

theorem Frame.tan_weak (a : Frame P m S b g H) (hx : x ⊆ S) (ht : t ⊆ S)
    (d : Disjoint x t) (k : #t=b.t)
    (f : Gap (Tan P (modulus m x)) u g) (hit : ∀ p ∈ t, Match (Tan P) m u p) :
    Large P (modulus m (x ∪ t)) H := by
  have h := a.prim (union_subset hx ht)
  rw [modulus_up m d] at h ⊢
  have e := (a.primes.sub hx).coprime (a.primes.sub ht) d
  exact SCrit.tan_weak (a.pos hx) (a.primes.sub ht).pos a.high
    (a.weak t ht k) h f.toFirst ((tan_system _).all_hit (a.primes.sub ht) e f.mem hit)

theorem Frame.ray_strong (a : Frame P m S b g H) (hx : x ⊆ S) (ht : t ⊆ S)
    (d : Disjoint x t) (k : #t=b.j)
    (f : Gap (Ray P (modulus m x)) u g) (hit : ∀ p ∈ t, Match (Ray P) m u p) :
    Large P (modulus m (x ∪ t)) H := by
  rw [modulus_up m d]
  have e := (a.primes.sub hx).coprime (a.primes.sub ht) d
  have q := (ray_system _).all_hit (a.primes.sub ht) e f.mem hit
  exact .inl ⟨_,(SCrit.ray_strong (a.primes.sub ht).pos f q).mono (a.strong t ht k)⟩

theorem Frame.tan_strong (a : Frame P m S b g H) (ht : t ⊆ S)
    (d : Disjoint x t) (k : #t=b.j)
    (f : Gap (Tan P (modulus m (x ∪ t))) u g)
    (miss : ∀ p ∈ t, ¬ Match (Tan P) m u p) :
    Large P (modulus m x) H := by
  rw [modulus_up m d] at f
  obtain ⟨v,rfl⟩ := (tan_system _).all_miss (a.primes.sub ht) f.mem miss
  exact .inr ⟨_,(SCrit.tan_strong (a.primes.sub ht).pos f).mono (a.strong t ht k)⟩

noncomputable def label (P : Vec) (m g : ℤ) (S x : Bits) : Bits :=
  S.filter (Match (Ray P) m (pick (Ray P (modulus m x)) g))

noncomputable def dualLabel (P : Vec) (m g : ℤ) (S x : Bits) : Bits :=
  S.filter fun p => ¬ Match (Tan P) m (pick (Tan P (modulus m x)) g) p

theorem Frame.ray_retain (a : Frame P m S b g H) (hx : x ⊆ S) (ht : t ⊆ S)
    (d : Disjoint x t) (k : #t=b.k)
    (f : Gap (Ray P (modulus m (x ∪ t))) (pick (Ray P (modulus m (x ∪ t))) g) g) :
    label P m g S x = label P m g S (x ∪ t) := by
  have e := a.ray hx
  have c : cross (pick (Ray P (modulus m (x ∪ t))) g) (pick (Ray P (modulus m x)) g) = 0 := by
    rw [modulus_up m d] at f ⊢
    exact ray_reverse (a.primes.sub ht).pos f (a.retain t ht k) e
  ext p
  simp only [label,mem_filter]
  exact and_congr_right fun _ => (match_iff f.ne e.ne c).symm

theorem Frame.tan_retain (a : Frame P m S b g H) (hx : x ⊆ S) (ht : t ⊆ S)
    (d : Disjoint x t) (k : #t=b.k)
    (f : Gap (Tan P (modulus m x)) (pick (Tan P (modulus m x)) g) g) :
    dualLabel P m g S (x ∪ t) = dualLabel P m g S x := by
  have e := a.tan (union_subset hx ht)
  have c : cross (pick (Tan P (modulus m x)) g) (pick (Tan P (modulus m (x ∪ t))) g) = 0 := by
    rw [modulus_up m d] at e ⊢
    exact tan_reverse (a.primes.sub ht).pos f (a.retain t ht k) e
  ext p
  simp only [dualLabel,mem_filter]
  exact and_congr_right fun _ => not_congr (match_iff f.ne e.ne c).symm

#print axioms Frame.ray_weak
#print axioms Frame.tan_weak
#print axioms Frame.ray_strong
#print axioms Frame.tan_strong
#print axioms Frame.ray_retain
#print axioms Frame.tan_retain

end ThreeCubesResearch.SCrit

import Dec28EBGridRoots
import Dec28EBGridSplit
import Dec27GEDiagonal

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

variable {p : ℕ} [hp : Fact p.Prime] {n : ℤ} {k : ℕ}

def reduce (hk : k≠0) : ZMod (p^k) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hk) (ZMod p)

theorem unit_of_reduction (hk : k≠0) (a : ZMod (p^k)) (h : reduce hk a≠0) :
    IsUnit a := by
  obtain ⟨w,rfl⟩ := ZMod.intCast_surjective a
  apply unit_cast
  simpa using h

theorem unit3 (np : p≠3) (k : ℕ) : IsUnit (3:ZMod (p^k)) := by
  have h : (3:ZMod p)≠0 := by
    rw [Ne,←Nat.cast_ofNat (n:=3),ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three]
    exact np
  simpa using unit_cast k (b:=3) (p:=p) (by simpa using h)

theorem norm_units {m : ℕ} (np : p≠3) (h : p-1=3*m) (hm : 0<m)
    (nc : ¬∃ t : ZMod p, t^3=n) (hk : k≠0) : Norms (n:ZMod (p^k)) := by
  have u : (n:ZMod p)≠0 := fun q => nc ⟨0,by simp [q]⟩
  intro x ux
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective x
  have nz : (b:ZMod p)≠0 := by
    simpa using (ux.map (reduce hk)).ne_zero
  obtain ⟨a,j⟩ := Dec27GE.Diagonal.classes h hm u nc b
  have na : a≠0 := by
    intro z
    apply nz
    subst a
    simpa [eq_comm] using j
  rcases j with j|j|j
  · obtain ⟨t,w⟩ := root_pp np k (a:=1) (b:=b) (by simp) na (by simpa using j)
    exact ⟨⟨t,0,0⟩,by simpa [N] using w⟩
  · obtain ⟨t,w⟩ := root_pp np k u na j
    exact ⟨⟨0,t,0⟩,by simpa [N] using w⟩
  obtain ⟨t,w⟩ := root_pp np k (a:=n^2) (b:=b) (by simpa using pow_ne_zero 2 u) na
    (by simpa using j)
  exact ⟨⟨0,0,t⟩,by simpa [N] using w⟩

#print axioms norm_units

end ThreeCubesResearch.FixedGrid

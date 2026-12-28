import Dec28EBGridLimit
import Dec28EBGridCompact
import Mathlib.Data.Fin.VecNotation

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

open PadicInt

def source (a : Fin 12 → R) : Vec R := ⟨a 0,a 1,a 2⟩
def target (a : Fin 12 → R) : Vec (E R) :=
  ⟨⟨a 3,a 4⟩,⟨a 5,a 6⟩,⟨a 7,a 8⟩⟩

def Works (n m : ℤ) (a : Fin 12 → R) :=
  Lift (n:R) m (source a) (target a) (a 9) (a 10) (a 11)

variable {n m : ℤ}

theorem Soluble.tuple (h : Soluble (n:R) m) : ∃ a : Fin 12 → R, Works n m a := by
  obtain ⟨U,V,x,y,z,e⟩ := h
  exact ⟨![U.r,U.s,U.t,V.r.re,V.r.im,V.s.re,V.s.im,V.t.re,V.t.im,x,y,z],e⟩

theorem Works.map {S : Type*} [CommRing S] (f : R →+* S) {a : Fin 12 → R}
    (h : Works n m a) : Works n m (fun i => f (a i)) := by
  have w := Lift.map f h
  simp only [map_intCast] at w
  exact w

variable {p : ℕ} [hp : Fact p.Prime]

private theorem extV {U V : Vec ℤ_[p]}
    (h : ∀ k, vmap (toZModPow k) U=vmap (toZModPow k) V) : U=V :=
  Vec.ext (ext_of_toZModPow.mp fun k => congrArg Vec.r (h k))
    (ext_of_toZModPow.mp fun k => congrArg Vec.s (h k))
    (ext_of_toZModPow.mp fun k => congrArg Vec.t (h k))

private theorem extE {u v : E ℤ_[p]}
    (h : ∀ k, emap (toZModPow k) u=emap (toZModPow k) v) : u=v :=
  QuadraticAlgebra.ext (ext_of_toZModPow.mp fun k => congrArg re (h k))
    (ext_of_toZModPow.mp fun k => congrArg im (h k))

theorem padic_of_powers (h : ∀ k, Soluble (n:ZMod (p^k)) m) :
    Soluble (n:ℤ_[p]) m := by
  obtain ⟨a,h⟩ := compatible (p:=p) (fun k => @Works (ZMod (p^k)) _ n m)
    (fun k => (h k).tuple) (fun _ _ u => u.map _)
  have g (k : ℕ) := images (toZModPow k) (n:=(n:ℤ_[p])) (m:=(m:ℤ_[p]))
    (A:=source a) (B:=target a) (x:=a 9) (y:=a 10) (z:=a 11)
    (by rw [map_intCast,map_intCast]; exact h k)
  exact ⟨source a,target a,a 9,a 10,a 11,extV (fun k => (g k).1),extE (fun k => (g k).2.1),
    ext_of_toZModPow.mp fun k => (g k).2.2⟩

theorem Local.padic (h : Local n m) (p : ℕ) [hp : Fact p.Prime] :
    Soluble (n:ℤ_[p]) m :=
  padic_of_powers fun k => h (p^k) (pow_ne_zero k hp.out.ne_zero)

#print axioms Local.padic

end ThreeCubesResearch.FixedGrid

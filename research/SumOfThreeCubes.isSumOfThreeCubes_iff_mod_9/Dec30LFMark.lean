import Dec30LFEliminate

/-! Finite forbidden scalar congruences precomputed independently of the chosen point. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


/-- The list depends only on the integer level, the price and the top modulus. -/
structure Mark (n C : ℤ) (L q B : ℕ) (V : Vec) (z : ℤ) : Prop where
  top : q ∣ L
  sub : B ∣ q
  prim : Prim V
  small : C*sz V^3*q < (B:ℤ)^3
  centered : z*2 ∈ Set.Ioc (-((q:ℤ)*B)) ((q:ℤ)*B)
  far : C*sz V^3*(q:ℤ)^4 < |z|^3
  dual_eq : (B:ℤ)^2 ∣ n^8*dual n z (V 0) (V 1) (V 2)

def Cuts (n : ℤ) (q B : ℕ) (V : Vec) (z : ℤ) (X : Vec) : Prop :=
  (q:ℤ)*B ∣ dot V X-z ∧ ∀ i, (B:ℤ) ∣ n*V i-z*(X i)^2

def Clear (n C : ℤ) (L : ℕ) (X : Vec) :=
  ∀ q B V z, Mark n C L q B V z → ¬ Cuts n q B V z X

omit [NeZero q] in
theorem cut_iff (e : (q:ℤ)*B ∣ dot V X-z) :
    Cuts n q B V z X ↔ Touch n B X V := by
  have b := (dvd_mul_left (B:ℤ) (q:ℤ)).trans e
  have g (i : Fin 3) := dvd_mul_of_dvd_left b ((X i)^2)
  have k (i : Fin 3) : n*V i-z*(X i)^2 =
      (n*V i-dot V X*(X i)^2)+(dot V X-z)*(X i)^2 := by ring
  constructor
  · intro h i
    have l := h.2 i
    rw [k,dvd_add_left (g i)] at l
    exact l
  intro h
  refine ⟨e,fun i => ?_⟩
  rw [k]
  exact dvd_add (h i) (g i)

omit [NeZero q] in
theorem representative (u : 0 < q) (b : 0 < B) (x : ℤ) :
    ∃ z : ℤ, (q:ℤ)*B ∣ x-z ∧ z*2 ∈ Set.Ioc (-((q:ℤ)*B)) ((q:ℤ)*B) ∧
      ∀ y : ℤ, (q:ℤ)*B ∣ x-y → |z| ≤ |y| := by
  let : NeZero (q*B) := ⟨by positivity⟩
  let a := (x:ZMod (q*B))
  have j (y : ℤ) : (q:ℤ)*B ∣ x-y ↔ a=(y:ZMod (q*B)) := by
    rw [←Nat.cast_mul,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  refine ⟨a.valMinAbs,(j _).mpr a.coe_valMinAbs.symm,?_,fun _ d => centered_le _ _ ((j _).mp d)⟩
  rw [←Nat.cast_mul]
  exact valMinAbs_mem_Ioc _

omit [NeZero q] in
theorem least {x y : ℤ} (f : (q:ℤ)*B ∣ x-z)
    (r : z*2 ∈ Set.Ioc (-((q:ℤ)*B)) ((q:ℤ)*B)) (g : (q:ℤ)*B ∣ x-y) :
    |z| ≤ |y| := by
  rw [←Nat.cast_mul] at f r g
  let : NeZero (q*B) := ⟨by
    intro e
    simp [e] at r⟩
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero] at f g
  rw [←(valMinAbs_spec _ _).mpr ⟨f,r⟩]
  exact centered_le _ _ g

#print axioms cut_iff
#print axioms representative
#print axioms least

end
end ThreeCubesResearch.LF

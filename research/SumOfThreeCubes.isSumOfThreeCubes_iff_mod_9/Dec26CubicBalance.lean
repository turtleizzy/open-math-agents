import Dec26CubicLocal

/-! Multiplication and elementary generators for a product of cubic
characters at arbitrary rational primes. -/
namespace ThreeCubesResearch.CubicLocal
open EisensteinResidual CubicFrobenius CubicJacobi PrimeImage

def Regular (l : List ℕ) (C : Eis) : Prop :=
  ∀ q∈l, q.Prime ∧ ¬(q:ℤ)∣C.norm

def Balanced (l : List ℕ) (C : Eis) : Prop :=
  ∃ f : ℕ → Eis, (∀ q∈l, Value q C (f q)) ∧ (l.map f).prod=1

def Cubes (l : List ℕ) (C : Eis) : Prop :=
  ∀ p : ℕ, p.Prime → p%3=1 → (p:ℤ)∣C.norm → ∃ u : ZMod p, u^3=l.prod

variable {l : List ℕ} {C D : Eis}

theorem Regular.of_dvd (r : Regular l C) (hd : D.norm ∣ C.norm) : Regular l D :=
  fun q hq => ⟨(r q hq).1,fun h => (r q hq).2 (dvd_trans h hd)⟩

theorem Cubes.of_dvd (r : Cubes l C) (hd : D.norm ∣ C.norm) : Cubes l D :=
  fun p hp sp dv => r p hp sp (dvd_trans dv hd)

theorem Balanced.mul (h : Balanced l C) (k : Balanced l D) : Balanced l (C*D) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hd⟩ := k
  exact ⟨fun q => f q*g q,fun q hq => CubicLocal.mul (hf q hq) (hg q hq),
    by rw [List.prod_map_mul,he,hd,one_mul]⟩

theorem Balanced.conj (h : Balanced l C) : Balanced l (star C) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨(starRingEnd Eis) ∘ f,fun q hq => CubicLocal.conj (hf q hq),?_⟩
  rw [← List.map_map,List.prod_hom,he,map_one]

theorem scalar_balanced (h : Regular l C) (hi : C.im=0) : Balanced l C := by
  refine ⟨fun _ => 1,fun q hq => scalar (h q hq).1 (h q hq).2 hi,?_⟩
  simp

theorem jacobi_balanced {p : ℕ} [hp : Fact p.Prime] (sp : p%3=1)
    {χ : MulChar (ZMod p) Eis} (ho : orderOf χ=3)
    (r : Regular l (jacobiSum χ χ)) (hs : ∃ u : ZMod p, u^3=l.prod) :
    Balanced l (jacobiSum χ χ) := by
  have ne (q : ℕ) (hq : q∈l) : p≠q := by
    intro he
    apply (r q hq).2
    rw [norm_sum ho,he]
  have hn : (l.prod:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro hd
    obtain ⟨q,hq,hv⟩ := hp.out.prime.dvd_prod_iff.mp hd
    exact ne q hq ((Nat.prime_dvd_prime_iff_eq hp.out (r q hq).1).mp hv)
  refine ⟨fun q => χ q,fun q hq => jacobi sp (r q hq).1 (ne q hq) ho,?_⟩
  have he := (kernel_iff ho hn).mpr hs
  change (l.map (χ ∘ (Nat.cast : ℕ → ZMod p))).prod=1
  rw [←List.map_map,List.prod_hom]
  simpa using he

end ThreeCubesResearch.CubicLocal

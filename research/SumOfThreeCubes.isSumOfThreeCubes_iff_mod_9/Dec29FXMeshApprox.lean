import Dec29FXMeshRadical

/-! Local approximations to rational triples of squared coordinates. -/
namespace ThreeCubesResearch.MeshSharp
open Stride MeshContact

abbrev QVec := Fin 3 → ℚ

def ratio (A : Vec) (D : ℤ) : QVec := fun i => (A i : ℚ) / D

def Low (X : QVec) (t : ℕ) : Prop :=
  ∃ (D : ℤ) (A : Vec), D ≠ 0 ∧ |D| ≤ (t:ℤ)^2574 ∧
    (∀ i, |A i| ≤ (t:ℤ)^2574) ∧ X = ratio A D

def Approx (T : ℕ → Vec) (X : QVec) (p t : ℕ) : Prop :=
  ∃ (k : ℕ) (D : ℤ) (A : Vec), t^18 ≤ p^k ∧ ¬ (p:ℤ) ∣ D ∧
    X = ratio A D ∧ ∀ i, (p:ℤ)^k ∣ A i-D*(T (p^k) i)^2

def Fits (T : ℕ → Vec) (X : QVec) (S : Finset ℕ) (t : ℕ) : Prop :=
  ∀ p ∈ S, Approx T X p t

variable {T : ℕ → Vec} {S : Finset ℕ} {A V U : Vec} {D E n C : ℤ}
  {p q k t s : ℕ} {X Y : QVec}

theorem ratio_eq (d : D ≠ 0) (e : E ≠ 0) :
    ratio A D = ratio V E ↔ ∀ i, A i * E = V i * D := by
  have d' : (D:ℚ) ≠ 0 := by exact_mod_cast d
  have e' : (E:ℚ) ≠ 0 := by exact_mod_cast e
  constructor
  · intro r i
    have h := (div_eq_div_iff d' e').mp (congrFun r i)
    exact_mod_cast h
  · intro h
    ext i
    exact (div_eq_div_iff d' e').mpr (by exact_mod_cast h i)

/-- Cancel a power of p in homogeneous coordinates, retaining the
requested precision without any auxiliary valuation. -/
theorem clean (hp : p.Prime) (rem : ¬(p:ℤ)^s ∣ D)
    (raw : ∀ i, (p:ℤ)^(k+s) ∣ A i-D*U i) :
    ∃ (d : ℤ) (V : Vec), ¬(p:ℤ) ∣ d ∧ ratio A D = ratio V d ∧
      ∀ i, (p:ℤ)^k ∣ V i-d*U i := by
  induction s generalizing D A with
  | zero => exact (rem (by simp)).elim
  | succ s ih =>
    by_cases h : (p:ℤ) ∣ D
    · have prime : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have a (i : Fin 3) : (p:ℤ) ∣ A i :=
        (dvd_sub_left (dvd_mul_of_dvd_left h _)).mp
          ((dvd_pow_self _ (by omega : k+(s+1) ≠ 0)).trans (raw i))
      obtain ⟨d,rfl⟩ := h
      choose V hv using a
      have left : ¬ (p:ℤ)^s ∣ d := by
        intro z
        apply rem
        rw [pow_succ']
        exact mul_dvd_mul_left _ z
      have smaller (i : Fin 3) : (p:ℤ)^(k+s) ∣ V i-d*U i := by
        have q := raw i
        rw [←Nat.add_assoc,pow_succ',hv,mul_assoc,←mul_sub] at q
        exact (mul_dvd_mul_iff_left prime).mp q
      obtain ⟨d',V',u,e,b⟩ := ih left smaller
      refine ⟨d',V',u,Eq.trans ?_ e,b⟩
      have dn : d ≠ 0 := fun z => left (z.symm ▸ dvd_zero _)
      apply (ratio_eq (mul_ne_zero prime dn) dn).mpr
      intro i
      rw [hv]
      ring
    · exact ⟨D,A,h,rfl,fun i =>
        (pow_dvd_pow _ (Nat.le_add_right k (s+1))).trans (raw i)⟩

theorem Approx.read (h : Approx T (ratio A D) p t) (hp : p.Prime) (d : D ≠ 0) :
    ∃ k : ℕ, t^18 ≤ p^k ∧ ∀ i, (p:ℤ)^k ∣ A i-D*(T (p^k) i)^2 := by
  obtain ⟨j,e,V,m,ue,r,div⟩ := h
  have en : e ≠ 0 := fun z => ue (z.symm ▸ dvd_zero _)
  have cop := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ue
  refine ⟨j,m,?_⟩
  intro i
  apply cop.pow_left.dvd_of_dvd_mul_left
  rw [mul_sub,mul_comm e (A i),(ratio_eq d en).mp r i]
  convert dvd_mul_of_dvd_right (div i) D using 1
  ring

theorem Approx.raw (f : Family n C T) (hp : p.Prime) (prec : t^18 ≤ p^k)
    (div : p^k ∣ q) (qp : 0 < q)
    (unit : ¬(p:ℤ) ∣ D)
    (raw : ∀ i, (p:ℤ)^k ∣ A i-D*(T q i)^2) :
    Approx T (ratio A D) p t := by
  refine ⟨k,D,A,prec,unit,rfl,?_⟩
  intro i
  have h := f.compat _ _ (pow_pos hp.pos _) qp div i
  rw [Nat.cast_pow] at h
  convert dvd_add (raw i) (dvd_mul_of_dvd_right h (D*(T q i+T (p^k) i)))
    using 1 <;> try rfl
  ring

theorem Approx.from_line (f : Family n C T) (hp : p.Prime) (prec : t^18 ≤ p^k)
    (div : p^k ∣ q) (qp : 0 < q)
    (rem : ¬(p:ℤ)^s ∣ D) (raw : ∀ i, (p:ℤ)^(k+s) ∣ A i - D*T q i) :
    Approx T (ratio (Square A) (D^2)) p t := by
  obtain ⟨e,V,unit,r,h⟩ := clean hp rem raw
  have dn : D ≠ 0 := fun z => rem (z.symm ▸ dvd_zero _)
  have en : e ≠ 0 := fun z => unit (z.symm ▸ dvd_zero _)
  have eq : ratio (Square A) (D^2) = ratio (Square V) (e^2) := by
    apply (ratio_eq (pow_ne_zero 2 dn) (pow_ne_zero 2 en)).mpr
    intro i
    simp only [Square, ← mul_pow, (ratio_eq dn en).mp r i]
  rw [eq]
  apply Approx.raw f hp prec div qp (fun dv => unit
    ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow dv))
  intro i
  unfold Square
  rw [← mul_pow,sq_sub_sq]
  exact dvd_mul_of_dvd_right (h i) _

theorem Approx.down (h : Approx T (ratio A D) p t) (f : Family n C T)
    (hp : p.Prime) (nd : D ≠ 0) (lt : p^k ≤ t^18) :
    (p:ℤ)^k ∣ A i - D*(T (p^k) i)^2 := by
  obtain ⟨j,prec,div⟩ := h.read hp nd
  have le : k ≤ j := by
    by_contra! bad
    exact (Nat.pow_lt_pow_right hp.one_lt bad).not_ge (lt.trans prec)
  have h := f.compat _ _ (pow_pos hp.pos k) (pow_pos hp.pos j)
    (pow_dvd_pow p le) i
  rw [Nat.cast_pow] at h
  have u := (pow_dvd_pow (p:ℤ) le).trans (div i)
  convert dvd_add u (dvd_mul_of_dvd_right h (D*(T (p^j) i+T (p^k) i)))
    using 1 <;> try rfl
  ring

#print axioms clean
#print axioms Approx.read
#print axioms Approx.from_line
#print axioms Approx.down

end ThreeCubesResearch.MeshSharp
